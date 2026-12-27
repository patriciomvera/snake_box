import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 1153022670414479392) (lf 90117)) (node (lf 1335331) (lf 119855827861588) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 918834387595395126) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 140752723378208) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646725) (lf 3457359) (lf 7969822198936891752496) (lf 1646725)) (node (lf 3959775243) (lf 819749695819005996) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 927853681478058060) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 118753900298300) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3506553) (lf 882809985133166652) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 112162668904506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 139646433427540) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056439) (lf 792710504258076684) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 9371765743541136310324) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844703002698) (lf 1022425976594284558) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1139548161054703836) (lf 1153025968144105492) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335429) (lf 3326247) (lf 7969930276531855818784) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1135026961925505114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 981884782378696758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 91266109374502) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3359067) (lf 8191210149419573297200) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 918828890037256236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 8855473095452583051340) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751535) (lf 1022425980218163268) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 3506559) (lf 120960775290940) (lf 12013723795)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586579) (lf 126451891093604) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 140752253452300) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 1080962875541815348) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8043708256622689763380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 1022421578950361108) (lf 16980353243) (lf 16980353243)) (node (lf 9408965512754617893054) (lf 1153018271696814102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 565253) (lf 3178809) (lf 828752495416639524) (lf 565253)) (node (lf 127004935774371) (lf 1144046255204073479) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893165251) (lf 918836585276473402) (lf 13893165251) (lf 13893165251)) (node (lf 1080992019110232232) (lf 1022435874480783408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758472331) (lf 3457381) (lf 1153040263674527792) (lf 13758472331)) (node (lf 1450033) (lf 981879284820557868) (lf 1450033) (lf 1450033)) (node (lf 52232238784583) (lf 981897976518230094) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488242360368) (lf 1044959922079203408) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 1135001672419213319) (lf 1153035866970128452) (lf 1237015)) (node (lf 31339772698647) (lf 17046683732) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054547) (lf 1144052852273938552) (lf 14967054547) (lf 14967054547)) (node (lf 17114783927) (lf 792711603769704462) (lf 17114783927) (lf 17114783927))) (node (node (lf 120957017686156) (lf 1144014369836744758) (lf 120957017686156) (lf 120957017686156)) (node (lf 4094074925) (lf 8855419039062914973748) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 124804636573718) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 792718200839471130) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204805) (lf 3195205) (lf 1153018272770555942) (lf 204805)) (node (lf 3825606697) (lf 131952938975276) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1144016568389894202) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 120958627897400) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3441009) (lf 1153025970560024632) (lf 5435957263)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 1035947767908483156) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 5903597691702104670220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214797333) (lf 688133) (lf 1153043564893814872) (lf 2214797333)) (node (lf 100617327796375) (lf 16107110512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060294) (lf 1022435872064864268) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2072827) (lf 1153003977911222292) (lf 2072827) (lf 2072827))) (node (node (lf 14966841499) (lf 1144026463994478597) (lf 14966841499) (lf 14966841499)) (node (lf 4228358193) (lf 1135006070466347060) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 124809334964250) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 792721499374354464) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3359011) (lf 999887084515196960) (lf 155655)) (node (lf 11208532131) (lf 131950455947348) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 927841586850152502) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1022418281489170468) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384601) (lf 3244369) (lf 855780690384879664) (lf 1384601)) (node (lf 11611234443) (lf 819749698234925100) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 112156897607756) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 122052435230780) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 3375485) (lf 1044939574134423612) (lf 1812111379)) (node (lf 33538661834773) (lf 12483067962) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178579145) (lf 1135026961187111002) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 828739301277106188) (lf 2056419) (lf 2056419))) (node (node (lf 1270064574753816586) (lf 837768490630152199) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717107974297) (lf 8043618184630142189620) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825607806998102042) (lf 1022439170734014478) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 1153040261795479572) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3457325) (lf 8560262115688654241824) (lf 1597575)) (node (lf 6641602578041397330052) (lf 8053882887) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163408068740) (lf 100063612010550) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500738601) (lf 1022431475763118118) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3490139) (lf 8560172052492199690288) (lf 13624270987)) (node (lf 97318390292621) (lf 927836087949836332) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1080976068808933452) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1022439174357893188) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 9060515845) (lf 17181671484) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 13825245262) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 1135039055815114852) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 1153003977508569102) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378011) (lf 1135006071204577332) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 927840487338524724) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 1022435872601735188) (lf 6376087631) (lf 6376087631)) (node (lf 17249059068) (lf 140747555176470) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1613957) (lf 3473723) (lf 140748494700580) (lf 1613957)) (node (lf 1035920284480454790) (lf 139647037456504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 140749300326448) (lf 1007725) (lf 1007725))) (node (node (lf 1171471) (lf 3424615) (lf 1153043562209460272) (lf 1171471)) (node (lf 7583703081) (lf 1144008871808630828) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465414) (lf 1144027563506303054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 124809335472216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 1144008872412823596) (lf 1153043563551637572) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 14630715482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716441) (lf 1022399588180606988) (lf 16577716441) (lf 16577716441)) (node (lf 66528440295513) (lf 1153022669206519822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14966595739) (lf 102263641899066) (lf 14966595739) (lf 14966595739)) (node (lf 11658900734477227950124) (lf 1035926877187637300) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6376005665) (lf 1022435872735952918) (lf 6376005665) (lf 6376005665)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3342661) (lf 1044926379994873894) (lf 598033)) (node (lf 11879653543) (lf 6862999537914772619308) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9298140900131284402234) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 140749837197368) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 3359091) (lf 7969930289725995352120) (lf 3288604689)) (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 126450683117652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 1152999579327774732) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 14630838362) (lf 1153049062854688862) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 17046683768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568620961942) (lf 140752723214348) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701))) (node (node (lf 14966841487) (lf 113258758045774) (lf 14966841487) (lf 14966841487)) (node (lf 4228259873) (lf 837769591886659638) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 1022413883174158368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 7674638256163890004000) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 7674701306558673305632) (lf 286731)) (node (lf 12013887651) (lf 139646433132549) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1035927976699134006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1022431475628900388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3391829) (lf 972874282441343024) (lf 1138699)) (node (lf 1417261) (lf 837764094328520748) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 1144026463994544204) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 17180680252) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422740499) (lf 3473789) (lf 1044942872669356092) (lf 3422740499)) (node (lf 31339638464533) (lf 138550948364346) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 9371981937213971415130) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 140746884087820) (lf 1859763) (lf 1859763))) (node (node (lf 1794203) (lf 927840484519739399) (lf 1794203) (lf 1794203)) (node (lf 833265998702641304) (lf 9297996781644673400884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 1022399588717477908) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953151) (lf 6493974572352735019030) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1153049058693939232) (lf 1335443)) (node (lf 810742502202318980) (lf 139646433263623) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027628456416746422278) (lf 9371981917422762115126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108807751488355205487591464) (lf 140752723427366) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3408225) (lf 7969930285327948841008) (lf 1155085)) (node (lf 130304007577741) (lf 9371873825534146887724) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1144026463994839116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 810742499852582956) (lf 1153035866567475262) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 138552290541646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1144052852273938532) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 6789122473134578204686) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 837769595309211702) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 98962758074420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070927) (lf 140752723279892) (lf 14967070927) (lf 14967070927)) (node (lf 3162371) (lf 1153035863883120662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3350935) (lf 8560226089090658467876) (lf 319495)) (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 8855364999165921312826) (lf 5973286983) (lf 5973286983)) (node (lf 1007727) (lf 101161714024504) (lf 1007727) (lf 1007727))) (node (node (lf 1216014781350232070) (lf 3342697) (lf 936849882932019256) (lf 1216014781350232070)) (node (lf 132503030833297) (lf 1135001672419835948) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945547) (lf 9371981930616901648462) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419314353) (lf 124809469722718) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237139) (lf 12214919222) (lf 990910679236673616) (lf 1237139)) (node (lf 101717107957927) (lf 16107044964) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667223) (lf 1022413881831981068) (lf 16577667223) (lf 16577667223)) (node (lf 13872496543863466164280) (lf 1153029266276384782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819112079) (lf 1144016568389681157) (lf 12819112079) (lf 12819112079)) (node (lf 8523341879) (lf 1144013269855141940) (lf 8523341879) (lf 8523341879)) (node (lf 193520355377184) (lf 1022407285701640218) (lf 193520355377184) (lf 193520355377184)) (node (lf 3195149) (lf 1153043560733065242) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 8560226090190170095654) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 8043591158634331406380) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1135009369001066554) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 124807320944700) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3506547) (lf 990910677626060856) (lf 10805715087)) (node (lf 12550840499) (lf 12214501430) (lf 12550840499) (lf 12550840499)) (node (lf 5436465229) (lf 139646433263700) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 15435874311) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 7600878312461798129716) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 1022405085873045518) (lf 8120901717) (lf 8120901717)) (node (lf 1711436586065690684) (lf 7674638249566820237332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 999903581619568782) (lf 1080977169327194190) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 3825606689) (lf 837769594302578742) (lf 3825606689) (lf 3825606689)) (node (lf 65427989127239) (lf 1022421579755667488) (lf 65427989127239) (lf 65427989127239)) (node (lf 3326229) (lf 8560081971703559094304) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 1153025968949411872) (lf 548899)) (node (lf 55528894308389) (lf 119855693725786) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 1144014369366638646) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 1044959919126413348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3539285) (lf 140749300006960) (lf 1812062219)) (node (lf 26941055082509) (lf 9297996777246626889772) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1035940071327170636) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 1022431477373730878) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3383707) (lf 120960238354492) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 119860458373196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1135026961187274842) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1153030365653811212) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373275) (lf 98964972798004) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 8855355988668131672116) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 1022413882368851988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106334) (lf 747680005542428694) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3522869) (lf 7010555471708161441828) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1135033558995271782) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736546106338197510) (lf 1144014369366933558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582792) (lf 138000520937520) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 1153035865627951152) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 1144008871808499756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1080977167783460942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 140752723689542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 981879282806915079) (lf 1153043563148984382) (lf 10268876947)) (node (lf 34638441930803) (lf 15435874388) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544308436063486623764) (lf 1144040757646000230) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 87971266199692) (lf 1035927978913873974) (lf 87971266199692) (lf 87971266199692)) (node (lf 8389107771) (lf 1135006070466052148) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 1022408384944848918) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 1153049058022850582) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3522881) (lf 1153049058962374692) (lf 1368199)) (node (lf 7046766631) (lf 113261241024556) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1035930175722389562) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 1022424879901212728) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3506539) (lf 1044936275599523896) (lf 1187857)) (node (lf 131953275011216) (lf 102266661453876) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858267791) (lf 1135020364117508174) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014896) (lf 1044959923018727518) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1677910037) (lf 12483354682) (lf 1153043564356943952) (lf 1677910037)) (node (lf 135802505339063) (lf 131956831289446) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 1022421578413490188) (lf 16577716423) (lf 16577716423)) (node (lf 1024123) (lf 1044956069359321102) (lf 1024123) (lf 1024123))) (node (node (lf 12819062935) (lf 112159246417996) (lf 12819062935) (lf 12819062935)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 1022424877887946778) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 6494001599448057430048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3391821) (lf 140752253665318) (lf 1646727)) (node (lf 15637881001) (lf 810742498980167724) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 1144016568390189114) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 108858295500860) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3408249) (lf 1044956072177893432) (lf 11879456909)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 5436448785) (lf 1144040757645852756) (lf 5436448785) (lf 5436448785)) (node (lf 2056437) (lf 1153009474932572172) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 983047) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136281) (lf 8486322028001467220020) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564262040) (lf 1022418280012775438) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131228) (lf 1153022669609173012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270361) (lf 1135020364855738446) (lf 270361) (lf 270361)) (node (lf 1441185969377509408) (lf 8043699250522946633782) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 1022435873407041568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 7674674284960909033504) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 855771894291857440) (lf 155653)) (node (lf 2617548835) (lf 6711574533) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 9298077847537477845046) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288167) (lf 140754333990944) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1253521) (lf 3490127) (lf 990893084902883376) (lf 1253521)) (node (lf 10994520700901422022666) (lf 8043600165833586163756) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980291) (lf 9298086866831360507980) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 124809065988156) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 891817184522125372) (lf 7674638256168252850316)) (node (lf 1482805) (lf 113262180548666) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 1144052852273938516) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639513) (lf 7527109350565335220276) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844703002650) (lf 1022431474152505358) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089087) (lf 1153030366190682132) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3244331) (lf 8191291205416773091360) (lf 1138823)) (node (lf 99517145063587) (lf 1144034161180262490) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115943860034904068) (lf 9298140897932261146678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 124805710315558) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3391835) (lf 1153025970023153712) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 9371864818334892130348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 1035940072535146572) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211023) (lf 1022431477776384068) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3539327) (lf 999917870841004092) (lf 14161207443)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 1135033558256894052) (lf 1794259) (lf 1794259)) (node (lf 8389566549) (lf 1153043559793541132) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698373275) (lf 1080962875676033076) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 927840485996347444) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 1022424877485293588) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 828744798835245078) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1155205) (lf 3359035) (lf 1153022670682914852) (lf 1155205)) (node (lf 127005875314855) (lf 1144046255808168048) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486173379) (lf 8855355991966666555450) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957033337000) (lf 124809335144496) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 11611021453) (lf 3506533) (lf 999920075367235632) (lf 11611021453)) (node (lf 3288703017) (lf 9298140892434703007788) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 9298140911126400680014) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 140751447810128) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256632912558071889926) (lf 1144008871808172037) (lf 8560262135479863541828) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 14630551642) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352199) (lf 16845135932) (lf 14564352199) (lf 14564352199)) (node (lf 2023655) (lf 7010555459613533536270) (lf 2023655) (lf 2023655))) (node (node (lf 10805797015) (lf 1144014369970962486) (lf 10805797015) (lf 10805797015)) (node (lf 8389107765) (lf 981883682867068980) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 1022424877619511318) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 1153018271965249562) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335877) (lf 3227973) (lf 828753594928267302) (lf 335877)) (node (lf 7046832169) (lf 11543707692) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 981886980059775034) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 124809335210040) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 3457393) (lf 990899682509619256) (lf 2214731789)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 1080983764853276756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 1089620) (lf 1153049062452035672) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917878626533526) (lf 124809334849548) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2089211) (lf 1153006176934510612) (lf 2089211) (lf 2089211))) (node (node (lf 12819030159) (lf 1144026464464650316) (lf 12819030159) (lf 12819030159)) (node (lf 4228358177) (lf 1144013269855305780) (lf 4228358177) (lf 4228358177)) (node (lf 59930430971973) (lf 1044959918455324698) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293455) (lf 7010555469509138186272) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3424547) (lf 140748226265120) (lf 286727)) (node (lf 11476967587) (lf 8053751815) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9298086854736732602422) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 90166597746724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646745) (lf 3260753) (lf 882802288551755824) (lf 1646745)) (node (lf 12550758563) (lf 9297978762848117375020) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1035940071327039564) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 124809468690492) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 3391869) (lf 140750239547452) (lf 3422724115)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 1144034160576069722) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 7674674273965792755724) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 837768495797583924) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 837768493448773684) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610379350227) (lf 1044959917650018318) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544365527102) (lf 140752253517844) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1153040262600785952) (lf 1204363)) (node (lf 774711505958748292) (lf 9060679780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112163609419908) (lf 1144014369366769718) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642281) (lf 1022435873809694758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3539291) (lf 1153029268558086192) (lf 11476885643)) (node (lf 95119232770189) (lf 8486430109994477797420) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9298239989218691383372) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 8926461959) (lf 140752387293244) (lf 1220629)) (node (lf 828761849185206420) (lf 126457662455886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 1144046255204073572) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 1153006176531857422) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094669) (lf 1144013270325116980) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078634) (lf 9298086853637220974644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604059) (lf 124809334915092) (lf 8523604059) (lf 8523604059)) (node (lf 141304291885296) (lf 1153025968278323222) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1153025969217847332) (lf 1105927)) (node (lf 8486322021408760414342) (lf 1144052852743716988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 927843783457488954) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 140752723509296) (lf 893003) (lf 893003))) (node (node (lf 1215980696489771014) (lf 3457383) (lf 1153049059767681072) (lf 1215980696489771014)) (node (lf 7583703057) (lf 1035922480349102124) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 8855473096552094679118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347153) (lf 1022439175700070488) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893331) (lf 12080685108) (lf 1153035867104346182) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967054487) (lf 1022405085738827788) (lf 14967054487) (lf 14967054487)) (node (lf 66528440295481) (lf 882783596854083598) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805764239) (lf 1080966174210916410) (lf 10805764239) (lf 10805764239)) (node (lf 1564735) (lf 1080962874132430900) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 124809334931478) (lf 5973352481) (lf 5973352481)) (node (lf 3293449) (lf 1153035864151556122) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3162439) (lf 140748628918310) (lf 335897)) (node (lf 12416524455) (lf 7527082324569524437036) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 9371927876426256826426) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 140752723574840) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 3391859) (lf 990906279579484216) (lf 5436088337)) (node (lf 3959840803) (lf 102266795671606) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092566125265038) (lf 131948912345172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 1153002877862707212) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 1089636) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 139654889193596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 140754333827084) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1711436586065756268) (lf 1153009475469443092) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900466610318) (lf 981897977524863054) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094107697) (lf 8043618185729653817398) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 1022418281220735008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 7969786161343779700768) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 7969849211738563002400) (lf 548875)) (node (lf 8338730055520019054755) (lf 139646903238740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1080963973643927606) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1022435873675477028) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3424597) (lf 120958090706992) (lf 1006739467)) (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 8855419052257054507084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 17181728828) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570224147) (lf 3506557) (lf 140750642249788) (lf 5570224147)) (node (lf 33538661720085) (lf 139650460008506) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118928) (lf 1080983765390327898) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 1153025967607234572) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 98964972666932) (lf 12550627475) (lf 12550627475)) (node (lf 101717040758936) (lf 9371783757939645825076) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956933029675210) (lf 1022405086275698708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887615) (lf 7010483406417541988374) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3391797) (lf 8560036937906308562980) (lf 1597587)) (node (lf 1368103) (lf 139647037456484) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1080963974181027894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 1022418282294476848) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 990906279042613296) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 1080958476085788716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 124809335324742) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 819749699241558060) (lf 990910678028714046) (lf 10182981044251920580612)) (node (lf 1098977826827436180) (lf 139651802185806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 9298240003512342544486) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 7010483402019495477262) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832378005) (lf 100064618512438) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 1035926877187506228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 1022401787874983958) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 1153040261929697302) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 3375425) (lf 1153035864822644772) (lf 581639)) (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 927843785873408058) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 124806918275128) (lf 909387) (lf 909387))) (node (node (lf 13892722831) (lf 3359083) (lf 972878680487854136) (lf 13892722831)) (node (lf 97318323159184) (lf 1144008871808794668) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858300559) (lf 1080977168320561230) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 127558584336488) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 12482723845) (lf 8560262142076933308496) (lf 12282159251)) (node (lf 101717107957911) (lf 983140) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 1022418279878557708) (lf 14967005383) (lf 14967005383)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966595727) (lf 1144016568389681159) (lf 14966595727) (lf 14966595727)) (node (lf 69823216705591) (lf 8855473082258443518004) (lf 69823216705591) (lf 69823216705591)) (node (lf 193519952724000) (lf 1022418280818081818) (lf 193519952724000) (lf 193519952724000)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3293511) (lf 1153035864956862502) (lf 1187975)) (node (lf 15637749925) (lf 810742497637990444) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1144016568390025274) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 138001460478012) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3539315) (lf 8191327247407931654200) (lf 11879456911)) (node (lf 12148170915) (lf 119858981978166) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1080990361923141716) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 6789122472035066576908) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 15436144742) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 819754093865517108) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 1022407284896333838) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050675347516) (lf 1153018271562596372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581619536014) (lf 113258758340686) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1441185969646010416) (lf 9297996782744185028662) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 65427989127207) (lf 1022424878290599968) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162391) (lf 1153018272367902752) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1153029267484344352) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 119855827943514) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 981884781036519478) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 140752723410980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3211609) (lf 7674701315354766327856) (lf 2885804043)) (node (lf 33538393350157) (lf 9371783753541599313964) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 1080976068271964236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 124809335259198) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 3408255) (lf 999913472794427452) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 13691027532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107603027) (lf 1144034160576233562) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 1153035863212032012) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 98962757812231) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 918833288083767348) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956382669815962) (lf 1022418280415428628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106302) (lf 1153012774138593302) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 106501) (lf 3359031) (lf 7674638258362913259556) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1144040758250029158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512067) (lf 9372080996614564446262) (lf 13490512067) (lf 13490512067)) (node (lf 131957033582760) (lf 1022421580829409328) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9887797121270329483268) (lf 3375461) (lf 990910677089189936) (lf 9887797121270329483268)) (node (lf 1062946280693907596) (lf 981879283478380588) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 113257751412814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 1022435876628267088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 1080958476085460999) (lf 1153030369411907652) (lf 12147925139)) (node (lf 34638441930791) (lf 16107044948) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 9372081023002843512934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798647) (lf 7674593210272011567118) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889287708812) (lf 1080963975187660854) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 33539064504365) (lf 1144013269855010868) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587355) (lf 1022413882503069718) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 6493974574551758274586) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3547567) (lf 792724797909237798) (lf 1630343)) (node (lf 3288670245) (lf 11543412780) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1080966172667183162) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1022425979412856888) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3285391) (lf 140749836877880) (lf 1140973581)) (node (lf 131953274978448) (lf 112162266251316) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609573945487) (lf 1144027563506466894) (lf 122609573945487) (lf 122609573945487)) (node (lf 8892402629997261095088) (lf 140752723886174) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797335) (lf 13691314252) (lf 1153049061915164752) (lf 2214797335)) (node (lf 101717107859607) (lf 15436021862) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 1022424876948422668) (lf 14966907031) (lf 14966907031)) (node (lf 1040507) (lf 140752253468686) (lf 1040507) (lf 1040507))) (node (node (lf 14966546583) (lf 1035940073541779532) (lf 14966546583) (lf 14966546583)) (node (lf 17114325175) (lf 1080962874669400116) (lf 17114325175) (lf 17114325175)) (node (lf 811043) (lf 1022425977399590938) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 7010510433512864399392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3440973) (lf 828759092486406192) (lf 1187973)) (node (lf 1400875) (lf 9297969755648862617644) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9372080998813587701818) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 124807857881148) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3424633) (lf 140752253812792) (lf 14026940557)) (node (lf 12282388627) (lf 12214796342) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 131949449314388) (lf 7583965257) (lf 7583965257)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 1106040) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 8855256909476329340980) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 78071969841166) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 855765297222090772) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270353) (lf 1144027563506122757) (lf 270353) (lf 270353)) (node (lf 1441184869865881632) (lf 918834386253217846) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563297027211302) (lf 124809335013408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 7969822190140798730272) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 936836688792485920) (lf 548869)) (node (lf 2886000675) (lf 9060515924) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9371864823832450269238) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1022408385884373028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384593) (lf 3178833) (lf 8191183127821809025072) (lf 1384593)) (node (lf 11611234467) (lf 819749696892747820) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 9371873843126332932172) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 14764761148) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3187075) (lf 936853181466918972) (lf 1204243)) (node (lf 31339638579221) (lf 12482936890) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 1080983764853358682) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 17046757502) (lf 50031738707979) (lf 50031738707979)) (node (lf 94300641405253634983526424) (lf 7600896326860307644468) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765696389844702937114) (lf 1022435872199081998) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 1153035863748902932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204359) (lf 3375405) (lf 8560226086891635212320) (lf 1204359)) (node (lf 99517413499043) (lf 126452897726564) (lf 99517413499043) (lf 99517413499043)) (node (lf 918844288368394372) (lf 9371927874227233570870) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 1022424878693253158) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3440987) (lf 7305793455477668479024) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 927836086876094508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 9298194953222417596492) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 98964972404743) (lf 140751984590908) (lf 12013756563)) (node (lf 134702591025317) (lf 13825114190) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728707) (lf 1144040757645852772) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797013) (lf 98964972961844) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 8486430114392524308532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 1022425976996937748) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304291885296) (lf 1153022669743390742) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1220741) (lf 3391803) (lf 855774093315112996) (lf 1220741)) (node (lf 127005875298467) (lf 138547525812344) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 918836586618650682) (lf 15503777987) (lf 15503777987)) (node (lf 909421) (lf 1022439173015715888) (lf 909421) (lf 909421))) (node (node (lf 13758734477) (lf 3539301) (lf 140752253747248) (lf 13758734477)) (node (lf 3288702993) (lf 9371927868729675431980) (lf 3288702993) (lf 3288702993)) (node (lf 52232238784527) (lf 1080977167783592014) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363537) (lf 140752723771472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1252013892092182534) (lf 1144008872278605868) (lf 1153040265016705092) (lf 1252013892092182534)) (node (lf 65425170161703) (lf 126458467762266) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564352151) (lf 1022395190134030348) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 1153018271159943182) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797007) (lf 102263641767994) (lf 10805797007) (lf 10805797007)) (node (lf 8389107757) (lf 9298140896832749518900) (lf 8389107757) (lf 8389107757)) (node (lf 6376071249) (lf 1022425977131155478) (lf 6376071249) (lf 6376071249)) (node (lf 3211529) (lf 1153022670011826202) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3260741) (lf 1153022670817132582) (lf 204817)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1022439173552586808) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3482023) (lf 1153029269094957112) (lf 3288473613)) (node (lf 3557187619) (lf 12080578612) (lf 3557187619) (lf 3557187619)) (node (lf 8191291231262545068174) (lf 119854821228628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958547) (lf 6789041407241773760524) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 688135) (lf 140752388325470) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060246) (lf 1022439170599796748) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056411) (lf 6493974571253223391252) (lf 2056411) (lf 2056411))) (node (node (lf 14966513807) (lf 1144026463994478599) (lf 14966513807) (lf 14966513807)) (node (lf 4228325425) (lf 9372080995515052818484) (lf 4228325425) (lf 4228325425)) (node (lf 59930430971941) (lf 1022407286104293408) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 7231979448788838760480) (lf 548871)) (node (lf 11476983971) (lf 9060679764) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9371873831031705026614) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 124805576097828) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646761) (lf 3342673) (lf 891809487940714544) (lf 1646761)) (node (lf 12550758539) (lf 9371765739143089799212) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 112158239785036) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 127550328954940) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 3416479) (lf 936856480001851452) (lf 5570207763)) (node (lf 33538930286629) (lf 131953878499386) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360118984) (lf 1035947769116541018) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056371) (lf 1153022669072302092) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 918833285130780677) (lf 1269899) (lf 1269899)) (node (lf 101717040857256) (lf 8855274923874838855732) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610379350219) (lf 140752723230734) (lf 122610379350219) (lf 122610379350219)) (node (lf 115457101795695841518534718) (lf 1153043560330412052) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3260721) (lf 140752253616160) (lf 1335435)) (node (lf 810740302977712260) (lf 138547525812324) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 8855473083357955145782) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 124809335062566) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3318163) (lf 8560181059691454447664) (lf 13624369291)) (node (lf 97318390243469) (lf 927836089292013612) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9372026965513663807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 140752723673156) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801122323) (lf 11543814188) (lf 140753058463804) (lf 46732801122323)) (node (lf 1098979476296319140) (lf 131955220676686) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369477) (lf 138546787582052) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 6125039686479826386958) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832328853) (lf 1144013269854748679) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078618) (lf 9371873829932193398836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8523604047) (lf 1022439171136667668) (lf 8523604047) (lf 8523604047)) (node (lf 17249059056) (lf 1153029266813255702) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 122887) (lf 3522875) (lf 7969876235535350530084) (lf 122887)) (node (lf 1035927981128999046) (lf 1144052852273938439) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4899528773) (lf 8043708259921224646714) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 140749300523056) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 3178857) (lf 855785088431390776) (lf 9961593089371192508422)) (node (lf 11216124826914660876304) (lf 9371981911925203976236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364644899552838074382) (lf 1035941172046774350) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 1044959922616074328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253527) (lf 12080701492) (lf 1153040265150922822) (lf 1253527)) (node (lf 93696104730988573316399126) (lf 139652607492186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667271) (lf 1022407284762116108) (lf 16577667271) (lf 16577667271)) (node (lf 66527500640313) (lf 140747018305550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112087) (lf 102263642062906) (lf 12819112087) (lf 12819112087)) (node (lf 4228341815) (lf 98964100382772) (lf 4228341815) (lf 4228341815)) (node (lf 193520355442768) (lf 1044959918186889238) (lf 193520355442768) (lf 193520355442768)) (node (lf 3326217) (lf 1153040262198132762) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3211591) (lf 1153025969352065062) (lf 598041)) (node (lf 15637749927) (lf 7600869300864496861228) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1080966172667314234) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 140749837393976) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3424627) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 3959840787) (lf 112162400469046) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092016033906830) (lf 8053882964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 1153003977374351372) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 1106020) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 6863008549512073887796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1022398488803180558) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 1153011674492731412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999887088542466190) (lf 1035941173053407310) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4094107681) (lf 837769592960401462) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076771388835266596) (lf 87967574491168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 990888685782564896) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 990896382364074016) (lf 286739)) (node (lf 1351717) (lf 139646433132551) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 100063611879478) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 124809335046180) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3473749) (lf 999895880608219184) (lf 1812045835)) (node (lf 33538124898341) (lf 8855274919476792344620) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 981896877006602316) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 17181925436) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 3539325) (lf 140750776483900) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 113263388508236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360086160) (lf 9298239996915272777818) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 7969876222341210996748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 98961684070407) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 918833285667848244) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 1022407285298987028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 1153009475603660822) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597603) (lf 3424565) (lf 1153012775078117412) (lf 1597603)) (node (lf 56628540137507) (lf 126451891093511) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736542807803314182) (lf 9372026953419035902006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404873) (lf 96763667513392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 8191291214212866113584) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 94566053740588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 981897974504915022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1022439174492110918) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 927836086473162759) (lf 1153040264614051902) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 14630469716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544308436063486623812) (lf 9372026979807314968678) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 7674566188674247294990) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832377997) (lf 100064484425782) (lf 14832377997) (lf 14832377997)) (node (lf 4094124085) (lf 1080962874132299828) (lf 4094124085) (lf 4094124085)) (node (lf 1827035) (lf 1022405086409916438) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 140752253534230) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3408193) (lf 1153040262869221412) (lf 1171591)) (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9298086856935755857978) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 855785090914435128) (lf 909355) (lf 909355))) (node (node (lf 13892706443) (lf 3391851) (lf 120958627577912) (lf 13892706443)) (node (lf 131953275011240) (lf 9372080991117006307372) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609573945543) (lf 9298239990318203011150) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419117745) (lf 17181728988) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1499287) (lf 12483338298) (lf 1153040265822011472) (lf 1499287)) (node (lf 105015777091751) (lf 16912449636) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 76972458213388) (lf 14967005335) (lf 14967005335)) (node (lf 13872496543862660726840) (lf 1153035863346249742) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966841505) (lf 1144016568994218042) (lf 14966841505) (lf 14966841505)) (node (lf 12819325111) (lf 1035926878395613236) (lf 12819325111) (lf 12819325111)) (node (lf 827491) (lf 84669039607834) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 738678303845810208) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3342663) (lf 8560262118987189125158) (lf 1253511)) (node (lf 12416589993) (lf 8486313016404165951532) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 8855473085556978401338) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 107758783856700) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3252619) (lf 8560262128882793775160) (lf 14026940559)) (node (lf 12148170899) (lf 12214632502) (lf 12148170899) (lf 12148170899)) (node (lf 7583965263) (lf 126451891093588) (lf 7583965263) (lf 7583965263)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 16107217008) (lf 10805780629) (lf 10805780629)) (node (lf 3825655833) (lf 8043600170231632674868) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1022408384407977998) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719069) (lf 828743699323617300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581216882830) (lf 1135020364721520718) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1441185969646010400) (lf 9371783759039157452854) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273252903) (lf 1022425977802244128) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 828750296393383968) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7674737335355692335136) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1080983766396960858) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 8486484158687564480566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 1022413883576811558) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3277145) (lf 7969849220534656024624) (lf 9597722763)) (node (lf 33538124849165) (lf 7600977387255553949740) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386380) (lf 112158239916108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1022439173955239998) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3441023) (lf 1044949469739221052) (lf 14161191059)) (node (lf 101716973740197) (lf 131955086458956) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 9372081016405773746266) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 1153040261258608652) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111123) (lf 1035926877187244039) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9298077846437966217268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766861) (lf 81370504724500) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099733975230) (lf 792716001816215574) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 172037) (lf 3408183) (lf 8560081973902582349860) (lf 172037)) (node (lf 10847144912192706764806) (lf 1135039056553410672) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13893181639) (lf 7600977394952135344186) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110232232) (lf 1022424879364341808) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731940491) (lf 3391845) (lf 8191327243009885143088) (lf 9731940491)) (node (lf 1062944631225090188) (lf 8486484153190006341676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 1144027563506171982) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 124809335406672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 1080958477629521964) (lf 7969930296323065118788) (lf 12147957909)) (node (lf 34638441930775) (lf 983124) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308434414017740820) (lf 1135039055815180400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 7969741115451901263886) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017735316) (lf 100064618807350) (lf 120957017735316) (lf 120957017735316)) (node (lf 68723570860085) (lf 981883681524891700) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587343) (lf 1022418280549646358) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 7674566195271317061658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204807) (lf 3359043) (lf 7674638259462424887334) (lf 204807)) (node (lf 3825541157) (lf 119858310889516) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 102262635135034) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1022431476971077688) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3375473) (lf 7674701319752812838968) (lf 2214731791)) (node (lf 1080961228892078224) (lf 113261777895476) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405666967695) (lf 9372081009808703979598) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107209818288) (lf 140754334498910) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825410071) (lf 13825515598) (lf 1044956074325377112) (lf 3825410071)) (node (lf 135802102669479) (lf 138553901154406) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 1022425976460066828) (lf 16577716375) (lf 16577716375)) (node (lf 1007707) (lf 1153043559927758862) (lf 1007707) (lf 1007707))) (node (node (lf 12819062927) (lf 1080976069815566412) (lf 12819062927) (lf 12819062927)) (node (lf 139650796044470) (lf 9298239976024551850036) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 1022431474957811738) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 1153012774809681952) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3457357) (lf 7010591507102250238000) (lf 1253509)) (node (lf 3959791659) (lf 9371756731943835041836) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 8486430127586663841868) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 114355853721660) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 3449251) (lf 1153043562746331192) (lf 11879587985)) (node (lf 12550824099) (lf 138550679928886) (lf 12550824099) (lf 12550824099)) (node (lf 7583965201) (lf 1135039055815114836) (lf 7583965201) (lf 7583965201)) (node (lf 2007251) (lf 7231862344203410636812) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 16912523388) (lf 14563942553) (lf 14563942553)) (node (lf 3825639449) (lf 819754096281436212) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 124804099702798) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606975708) (lf 120956211658772) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319065) (lf 1144027563506122759) (lf 1319065) (lf 1319065)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 1022439171941974048) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326231) (lf 990893083829141536) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3293467) (lf 972865486348320800) (lf 90119)) (node (lf 87650737709102135901454371) (lf 126452897726548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 8043708257722201391158) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1022413883442593828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646737) (lf 3211601) (lf 1153022671488221232) (lf 1646737)) (node (lf 12550774955) (lf 8855256905078282829868) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 15235514428) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3219847) (lf 972881979022753852) (lf 1543675923)) (node (lf 33538661834789) (lf 119859250413626) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595529) (lf 119854821310554) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 1153018271025725452) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982567772170) (lf 819754097288069172) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101717107974313) (lf 837768492375031860) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696388194831515674) (lf 124809334865934) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 8560262109091584475156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3440941) (lf 1153035864554209312) (lf 1335431)) (node (lf 99517413531813) (lf 8926462052) (lf 99517413531813) (lf 99517413531813)) (node (lf 109964384813188) (lf 1035927976699265078) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500738633) (lf 1022425978204897318) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3473755) (lf 7969876242132420296752) (lf 11476787339)) (node (lf 97318390292645) (lf 8043708252224643252268) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9371981929517390020684) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 124809335308356) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 8926167047) (lf 122060555403324) (lf 14161240211)) (node (lf 134702591025301) (lf 119860592590926) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 131949449314404) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 1153002877996924942) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797005) (lf 98964099989511) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 8855364995867386429492) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1022431474555158548) (lf 1826911) (lf 1826911)) (node (lf 141304291885296) (lf 855766396733718550) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1351813) (lf 3440955) (lf 120957285400612) (lf 1351813)) (node (lf 819747502366670982) (lf 139646433427463) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503843527) (lf 9298077849736501100602) (lf 15503843527) (lf 15503843527)) (node (lf 893027) (lf 1044959919931719728) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 8560289146082511536176) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 1080958476085919788) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 1135020364117344334) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191877809) (lf 140754334384208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1252030384833748998) (lf 1144008871808172039) (lf 140752253911108) (lf 1252030384833748998)) (node (lf 93694038668630720082395158) (lf 131956025983066) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967054535) (lf 1022398488668962828) (lf 14967054535) (lf 14967054535)) (node (lf 2023607) (lf 828740400788733966) (lf 2023607) (lf 2023607))) (node (node (lf 12819112091) (lf 981886982408585274) (lf 12819112091) (lf 12819112091)) (node (lf 68723570810925) (lf 9371927873127721943092) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376071201) (lf 1022431474689376278) (lf 6376071201) (lf 6376071201)) (node (lf 3227913) (lf 140747823611930) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3293509) (lf 855775192826740774) (lf 335889)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 981886981401952314) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 1044959920468590648) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3539313) (lf 1153030368606601272) (lf 5435957261)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (node (lf 8781587041621250719886) (lf 1144034160575987796) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 1106004) (lf 140753059414120) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 16912449656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004269683425430) (lf 1044959917515800588) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2056379) (lf 7010483405318030360596) (lf 2056379) (lf 2056379))) (node (node (lf 14966841495) (lf 1144026464598868044) (lf 14966841495) (lf 14966841495)) (node (lf 4228325409) (lf 7527109351664846848054) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 1022408385615937568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 7305703374689027883040) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 7305766425083811184672) (lf 155659)) (node (lf 12013854883) (lf 138547525812308) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 981884780365381686) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1022424878559035428) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7379454317793767374980) (lf 3375445) (lf 936845484885508144) (lf 7379454317793767374980)) (node (lf 837764100167843978) (lf 7527109346167288709164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 127558583386172) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 3441021) (lf 120959432949820) (lf 1812127763)) (node (lf 33538930286613) (lf 12483231802) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 9298194960918998990938) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 855760899175579660) (lf 1859795) (lf 1859795))) (node (node (lf 1532059) (lf 918833285130780679) (lf 1532059) (lf 1532059)) (node (lf 101717040857240) (lf 837768494790950964) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610379350171) (lf 140754333843470) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953183) (lf 1153006177068728342) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1153043561135718432) (lf 1597579)) (node (lf 810742502000967812) (lf 139646903238756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151028807) (lf 1035927977907241014) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 1044959919260631078) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1153030368069730352) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 9298086849239174463532) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 1135019264605880396) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 1022431477910601798) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 11543830572) (lf 1153030369009254462) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 13825409102) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972369429) (lf 139646433427556) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 6493974567954688507918) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 1144013270459334708) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998013082) (lf 981883680853753908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451407) (lf 1044959918052671508) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249042672) (lf 1153030366324899862) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 188423) (lf 3309885) (lf 1153030367264423972) (lf 188423)) (node (lf 1035927981061849222) (lf 1144052852877934716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 927843784531230778) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 140754334122032) (lf 909411) (lf 909411))) (node (node (lf 1216014781417381894) (lf 3309929) (lf 882806686598266936) (lf 1216014781417381894)) (node (lf 132503030833321) (lf 9372026947921477763116) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858300615) (lf 9298194954321929224270) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 140752723837016) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159251) (lf 12214902838) (lf 1153043563685855302) (lf 12282159251)) (node (lf 105015777091763) (lf 15435874404) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564253847) (lf 1022408384273760268) (lf 14564253847) (lf 14564253847)) (node (lf 13872496543863466164312) (lf 1153025967741452302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595735) (lf 1135009369739460666) (lf 14966595735) (lf 14966595735)) (node (lf 8523341883) (lf 1135006070466183220) (lf 8523341883) (lf 8523341883)) (node (lf 193520355442720) (lf 1022405086678351898) (lf 193520355442720) (lf 193520355442720)) (node (lf 3178765) (lf 140752253567002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3227975) (lf 1153030367398641702) (lf 598057)) (node (lf 11879653541) (lf 810742496564248620) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 102262635266106) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 104460248924220) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3473779) (lf 1153035866164822072) (lf 9731956877)) (node (lf 12282405043) (lf 113261912113206) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 138546787418196) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1153006176397639692) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 15436128358) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 7527091336166825705524) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1022399588314824718) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756220) (lf 792714902304587796) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 999903581619568790) (lf 1080977169192976462) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4094042145) (lf 8855274924974350483510) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 124805307662368) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 8191147090228696973344) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8560145022098342395936) (lf 548883)) (node (lf 55528894275619) (lf 139647037456468) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 1135007169977679926) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1022439172210409508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2885787659) (lf 3490133) (lf 1044931877553012784) (lf 2885787659)) (node (lf 33538393350181) (lf 837764096744439852) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1022424880303865918) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 3359103) (lf 972891874627551292) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 13690896460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823225868432) (lf 9372026973210245202010) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007157) (lf 1153029266142167052) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 98965106884660) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 918833286741590068) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1022408384810631188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140203773386943) (lf 1153011674626949142) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 792723698397610020) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 126452897874022) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12027736546106405347334) (lf 1135007169977974838) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132506789404841) (lf 124806381404208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 1135001672419541036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1035941170838667342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284720644) (lf 981879282806915077) (lf 140752253861950) (lf 10182981059645284720644)) (node (lf 1499191) (lf 819284) (lf 1499191) (lf 1499191)) (node (lf 12544182333624451366932) (lf 1135033558257041510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832279693) (lf 1035927978779656246) (lf 14832279693) (lf 14832279693)) (node (lf 4094124077) (lf 98964100251700) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612367) (lf 1022407285433204758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227907) (lf 1153043560464629782) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3440961) (lf 140752253648932) (lf 1237127)) (node (lf 3825541159) (lf 112161729380396) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9371873833230728282170) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 1022421581366280248) (lf 811083) (lf 811083))) (node (node (lf 927820697673220230) (lf 3457387) (lf 999900278654730296) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 100067638165556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405666967751) (lf 9372026966613175435342) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107210014928) (lf 17181925596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253401) (lf 12482723847) (lf 140752254009424) (lf 1253401)) (node (lf 105015777091735) (lf 17046683748) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 124803965485068) (lf 14161600663) (lf 14161600663)) (node (lf 13872496542763149099064) (lf 1153040261392826382) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403111055) (lf 927853682484691020) (lf 10403111055) (lf 10403111055)) (node (lf 140200551866551) (lf 9298194940028278063156) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 124804905009178) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 1153011675298037792) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3375437) (lf 1153040263003439142) (lf 1384583)) (node (lf 15637815465) (lf 8855247897879028072492) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 1135009369001230394) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 124807723647036) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3375481) (lf 1153040264211398712) (lf 10805715085)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 7583965261) (lf 1135033558256894036) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 7674566187574735667212) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 1089656) (lf 12416393365) (lf 12416393365)) (node (lf 8120639543) (lf 819754094939258932) (lf 8120639543) (lf 8120639543)) (node (lf 12691900403601361141784) (lf 1022413881966198798) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304224653533) (lf 990893083023835156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 1135020364117164039) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 7600977392753112088630) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563847118798918) (lf 1022431475360464928) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 7010591498306157215776) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1153030366995988512) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 119855828107354) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8855419040162426601526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1022418281623388198) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403029131) (lf 3342681) (lf 990896383437815856) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 8043699245025388494892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 1144026463994675276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 3473791) (lf 140751447654460) (lf 10403111059)) (node (lf 101716973740181) (lf 13691191372) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 1080990361923141732) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 1044956069225103372) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 1035926879402246196) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9371864822732938641460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 124804502355988) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 7674638250666331865110) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 303109) (lf 3424567) (lf 1153018272636338212) (lf 303109)) (node (lf 10847144912192639614982) (lf 1144046255204073477) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 8043699252721969889338) (lf 15503794375) (lf 15503794375)) (node (lf 128108541313192) (lf 1022431476434206768) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11610988683) (lf 3424613) (lf 8560262124484747264048) (lf 11610988683)) (node (lf 1062946280693858444) (lf 8855419034664868462636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523139599) (lf 8855419053356566134862) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 1022439175163199568) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 94566926450732) (lf 8560226106682844512324) (lf 810731505810817156)) (node (lf 65425170178103) (lf 16912449620) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544308436063486509076) (lf 9372081028500401651824) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089207) (lf 1153012773601722382) (lf 2089207) (lf 2089207))) (node (node (lf 120957017735308) (lf 1135007170716205110) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860077) (lf 8486484157588052852788) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 82470016352278) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 1153009475872096282) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3178821) (lf 7969786164642314584102) (lf 598023)) (node (lf 7046766629) (lf 11543543852) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1135009369000935482) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1022435875017654328) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3408241) (lf 990896383974686776) (lf 3288473615)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 119853479051348) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 140753059471464) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972893719) (lf 13825531982) (lf 140752254074968) (lf 5972893719)) (node (lf 135802102669463) (lf 139653412798566) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577519767) (lf 1022431474018287628) (lf 16577519767) (lf 16577519767)) (node (lf 1007675) (lf 1153049057485979662) (lf 1007675) (lf 1007675))) (node (node (lf 14966546575) (lf 112159246712908) (lf 14966546575) (lf 14966546575)) (node (lf 4228358201) (lf 9372026952319524274228) (lf 4228358201) (lf 4228358201)) (node (lf 1859779) (lf 1022435873004388378) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 6789194540624220913696) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3490125) (lf 7674674293757002055728) (lf 1384581)) (node (lf 3959775267) (lf 7527091331768779194412) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 8855365009061525962828) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 124808529051708) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 3473785) (lf 1153049060304551992) (lf 14027071633)) (node (lf 12550824083) (lf 139650191573046) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1144046255204073556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 1153011673955860492) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 16912449543) (lf 14564139161) (lf 14564139161)) (node (lf 8120639541) (lf 9297978767246163886132) (lf 8120639541) (lf 8120639541)) (node (lf 50033349713947) (lf 1022424877082640398) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 140747420958740) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319057) (lf 1144027564110495822) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1044959918857977888) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162395) (lf 8191183119025716002848) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17de35285f68f8f23d43e38070a55b4ab403852af80e24abc10e52cf917e23f448752cd82e2023a3f9c9050fe54b2e0bd92b691d7243447586f4a59314cc3e4c7c900e11fa648387e8a58f01c405992c58fa21f12961c10702894b061e78b6aa57f0d2c48e883f91fa20fa95ec72911db23f447686f49067243441947db920a1f6a5f9c3cf07a22fca3e8c9070fa14aee0aa8368a57305f495bc0fd011d4ad607f808ea5671f4448387f49437013c3fa81449433286c50c808ea56301c410f92af901e1f123e4c7c90266236c3f652ad8f8e23d444452ab85a2023a954c27505a5204647a8810a54f28bc519808ea54b03d40475177a2ee0fca951c17f011d4a8613e83bf07411dae8bc87230c961daa94fc25b04394a7693f85990cf214ac2948289050a00da94dc18f23094a6617f82fd090d4a5e426885b11554a563b1873d0d621e6a949c75f07a622da8d7d1af114149ae935879a910722e444152918202023a947c85b10994a36237856291972394465520d8ebe0f4c90647878eb61e1c376839ca51722c42e75289a3622422943c75f079a4832942c1010a2e023416e487990f24a0e48688b0a5031cdc3528784a4ff19c438785988c7718ec93ec275072949ee28184e6a4f31204258527788da023a93ac76722de0ec48b882fd05fe48ca939c6910f591ffe48287fea3ef47dc038516f8ece19dc145828d22dd49c6239808ea4df181431f47c18f822092936c6930dad48a63509228a4d71c1c1d548d78d421e1232ec8d70cb949a63568798a4cf1a54245924aa4cb1cfc3cc52318ece1c4c17e82ff2462166a3ddc7bb1215498e27986bea45b0bdc90a521b8eba11e4345921aa4531d74451922d2451494e0c79252a4c31a6c92e525f850e497606282baa45b22843c287c10dc648b292dc919114148a63ae85850b06194c914478b8eb61e2a92cc6a90f151e7e356879e922f242c4868854916f1ce43c448a38eb2245c48d87c10f76242445192588f7b1ef445b52598b0a160c32586e50ed5495e1f6902ea4ab168c25b52538ece0bdc1ea83aca4a31d9c1ec87a085b309dc16942d585b2021416a524f8ece068c912524d8e8e05541b6456991421f0446e86be8ac715a43828562a4971abc33c5249891a122401b52478eb61dac8fd92458eb61cdc35287868bf7175c2fd52438bba1acc22387430c2149063918bb6a47f1e8c3cd48d38f82234c32e523d8d2a4774124523b8bba178412448a98f7a22a291cc5af0eb648dc3b589090f82228448b917ea46f16bc23d86a90eb61b8c37287850a26160291ac90d114548ce2489231891e00da243c487090600da917c7850a27144c451522d92121daa915c2c70d792326464891ca4531bac3c252278bbe178401b52258a4616d42cd487d91ca21f2911c19b033e00da910c6bd243f242c48688de8f671ecc3ed80cca43b1a6c8ea521b92361eec45189170f8224243b586e50b0148663ad8786a42b1d1c90a5217818a0ae28fdd1fb122d48560aa8366a4271c4c2b548c991fa23221c7c38f0cb9484607c82daa41f031415e520d85d20e72905c67f24131d643b5520788d615e2902c5230e8e16d40aa856a8f0b1d6c3c252039142246443b520182fe0e528ffc4f50d7d47f645091fb923224228fcc117027d091e02c8246a3ef236c3e451f5880a11222ffc0590bfe09228f9c04704ce0824116433580820594299813686570cac37f8334a3e301641348246a3df047408d871480c7019c0318095016547b617883aaa3d7118c26b8510a3d315042a48714a3cf01140bb808ea3cb082411551e3865609cc31f51e180b20a1412451dfa01e114c80b51dd84d2099c15b51db87524766106828ea3af118423184b0a3ab1d9c1438678a3a7010c15984ad018d474602c826b011d473e2428678a39b15642a98714a397016c233808ea39340c435c9026a38f17743b1873d0e2947160d28332a38706c419951c18da20e4c0458640a37f11c43678640901f241c40751bd84ce0164104824a90d7241443551bb8f821dce4848772a37311c404751b792121f0442188e9073a196437a46478c8e193437a839d236b23b447e884691b321fc32e87bd11b146ce0ce81a1006d46c648c8842a35f246445745138f76246a286c50d010e144a8d6c4f108ee12728b6d16d0b3546ae2208036a353440478784972209469e27885d0a31b17543948689231946961b883f4a33f1d942cf919ea3470bc419951a19142146c20d87c1111e14d28cec5a103221d848ce519f832246762da919b8a4616528ccc7470e2945fe3ad86a908f61e14375858090b31d948bf47bf8f7e21628cbd175115d46563b8864d073916c63b285230b62122c2c9518f8eca148c2d8848b0b3521163ad918f0f8224248c488450f76246c3c4878b0dc619143b65189873e1b9c8c45193923646464868844a31f1d6c4218917073e1bb43c4518d843617b28c5c4f10b9946261d0864d0ed9461e3ad88a111461f043dd890912361dac3228784a30b0a1c1d751838c261d428c0c5710ea545fe24585230b35235632e891b071f243446a438d871e02241c6517d8e321a2c3b6517b8e3e0dfc3a951798eba146c2c0517790a645d648c8916a2e71a341e28770a2e3166438983b0a2df16648b6c5290a5600da8b5c7410f4118ee041808905b918e631c808d0c75) (ReplayFast.packedGroup 6 0x1a1c91e5353a53e45c29a8c91b246a45c28c4d18922d14d3e8fe876ca69b1a343b6534b84ca095c477476ba46a1eec3b553498f6a1f729a3c1430fe61ee23bcc6650ef14d168d785cea68717a49a0c535267f225c461533d8d16482299dd1fd0edd4ce635a9264a66f15c42e6531b8b461a5c3bf53198836452296fc6970b461de296bc4790b014b2e21384b4a58709bc11852a188f6160294fc5351126229294ec71d24d715c43a752478d16491a91fc5230b2548f620d85e8a41f09dc32051c18d6a1e62272c66d09c9465683b85f52299462687e874d22c145fe4548580a2e7185c3a7517188f245e28b6c03b25bd24663b2929c921b1d648ca476b8eb21daa483c059247919263b2916c8c8f192432349058eb2462247ec76324d523ee13a91c091eb1d9c8b848f38b5e45fa478c4a3263523be2eb931891d3013c96145f78bae17da472c76325ad238e13a92ca91b71d7c95048d1807e4a7a467c75922e5231e34d920e917b1d8c91f48b78eb622da1d0c75f074117a62ea85e8826300f4098421f807e087a110c03f0441087601f821c883f010420f441d80821072210c041084102de01d80b6817300ec05c40b3807602ca05ac03b016902ee01d80ba828b013c0a24147809e051a0a1c04f028504d601e81348197013406540cd809a0332068c04d01a108e602882388477014411d423780a208da11fc051047d04de01e813688470104211423d80a208f2099c03d026510ce0298432886b014c21a443180a610c221cc053087110de02984368f131d6c3c445f98bae17e2448c90d112122e648688bc8f9b24643e644039232100a3e5c9190f95222e48c88c69077246441d401b91b6006a432c8db10c9207646d881c9027236c40947d591b61f52416c8db10591f8646d87e090e3236c445486f91b621c23dbc8f50f6d218e47a8862903723d440d47f791ea1fda3f5c8f50fd5216e47a886e9073216c41c482b90b620aa44bc8b9112d21fe45c887e8cbb239432e48bf91ca238a103c8fd040d22b647e88fa906b23f441a489391fa224a434c8fd117d21464288868913f2144468488d90a2227a43ac85111192186428887490bb22b4467484f915a213a417c8ad105d207e456881e902b22b440a47b5920e1ed2411c90710c1200648388008f6324143d84817920a205a37ac8f30de9202e47886f4901323bc37a47cd91d21bd2201c85d08050a0e4118282840f202c10347cb9012081a038c7cd00e11f163e580708f871f1403847b98f8601c200dc7b900351ede3db801a8f6b1ed400d533588361a1c393849f01620af410a85eca4b31d6c92c439d8ebe0e721d2c75f07490e7e3af839e87471d7c1d147718eb21dc28bec75922f91e363ad878c8b0b1d742c245898eba16222c0c75d0b01160e3ae85828b0f1d742c345eb8baa17aa2f6c5d50bd94c5602d9314a62f016c98b52db8ec64b6a96cc5dd25b14c0e2819302a5071a4c941525f8d36497a8c2c76723094a6e3b3929a8f3f1d8c3cf52698ec649a2932c76324c917fe13485fea667099c12351f9808a47e28fac05b23e948963b29224a3371d948cd51ed8ece47b28f2c26723c9476e05591daa3a703ec8e951bf84f246fa124c0590491092e02c824a849f0164127444980b611223cec7630f391e6e3b1879a8f331d8c3cc47a18ec61e828b5c76322d5093602c824c8457011c11545978eca165a2cac7650b290ece3b383b28b371d942cd45938eca164a2ccc7650b311df63b0877c8427178410944118bbe104206bc05501ad18462ee8610818f010c063413f808a04fa307c5dd0c1d18362ee860c8c17177430546098bba1822114c047045108c60238230845b011c116422f808e08ba212c049084910a60248428884f0124213442b809210aa1d5c76707550eb63b383ac875f1d9c1d743b18ece0ec23c0c7610f011dfe3b0877e8ef71d843bd47798ec21de2980c047260149fe3b2927ea477016491d533185360a5c77f47b18f62006a054c0a90cf14cbe03881310fd21f12996cb63058e2992995c71502524c8a994c673051a0a2c38a93278a4a149c01b5325a016447c2e59124a64719cc33880af244d4c8682d907b06823e7298fd00b21b60fc484c531d838206f404f80c6a637134428753198d4a17e298bc4cf262b102c2244fd5a06e0fa47ea53138d12086c14f531185ee0f54926530f80b6158a265c47709e2132a986d0fd07e240ba985c6a516b94c262d685ab19854c1e24680d5015d4c160bf838aa6071abc24084e8a60301dc013822ca5e3015c02c836ca5071abc28186dc909b213442d92f0a3771d648dd490ba2ea22ea421d28312151f063e088428ee71c8434287590ee54bfe39086850edb1d643b652fd906e20a64728828a5f741247bf831121b54be623d9178a5ef1ffc0c3476f8eb21dba440c8e511014bd61e78954a37746ec42145438a861c52976c21b25d94bce1718314a5e3248c92252ef808a011c8d152ed8d12175439483c105c20dc42f592eb862a230646088e5106d4ba613e83b7250d4b9e45f88fd104d4b9633786dca36b46d437a52e384363832970c2531c5d4b169628070a5bf01c496280baa5bb01ec03f82d2a5b71ab43cd52d98d56182a96bc5c124d14b568d888529143228448c88af0b994b4e901849aa5a3239446047b3809a1eca067c04d019d)) (q (ReplayFast.packedGroup 6 0x404c807844b0af1529e2538424a94b042409954a3a92602da80bc0a701ad403e80b9013201b115c806845b2022112c228900f080a10942539014a9431fa4099549f820e527609987e729371fcc4745499902a1fbaa4bc817047552561a082030475522e049948aa9271f443ee548da83202d2a14c13123bf50a40a250178106112c80b94950a1e40442278455201e40342028424a02f05cc7c981791ece02240368069092a405c8069493292e40442548ef52932477c26c8f330126523447454998a06112c3215497a02e40342259496a927405c806844b29264044a4bc44f289a403aa49d017201a020c2258515292651348ef5017810602242258459089a115480b900f2022525ca498514a92f111c2818640a92b112ca4c9497292a4042a4bc44b089e1154a4b900ea933112c80b91df08b2525e22084252019525628b94938d9e4062a48c0930199522e066948b0fb9523e0878189028a1fdc401548d8fea522e3e880b48f0f45d48d88786a9131c443818368a90f1d7ca42865d1092247c3c354858dd21bc4a41d21923260e72a29c48b0b72166a8d5d32728a615840a891aaa9030a1c9ae82f105fa0aec15e947f84de08b2910d221241151f6197947b866651e6138822aa8ef0b841b88314a8eb056ca33810f28e71f7c3fb8144a8e3080c11d946f8bde18fa93bc04924ed51ae3b3943b0ece1d84a35946d97220edc53d546b8ece1d849c9c3c1076a2a62965c09d018d473635785030902473434984e325961b6c13c8467272618faa2fc535112223e2a2ec8ad0ea14e4e3578503090247349c9544f8e4e1ca438d8bb6a247448c88b85c9200d51263229218a8831f3447b54378dda0e72965c6af0a0612048e684e909c650dc349827501e650fc965944128914b2e3578503090213a407984e30d260d64965543f8ec21d8c3d451cd83d2140c357848109ce140c3578693287e1b6ca1b82750f2a12043d487610cf24734043846105a60aa425a51cd89021e543d4827528be51748e6944f01065122a2fc48109621104213543f8902140c357827903d2139c233863f0a06120435781e909ce119c3ca86930886517ca1f5469821e050aa33c099019951963fb8142a86f1abc2818703090250daa31c45b1d8151861c6839302ee0cca319c7c510ba18caa2fc5a30f5151763ba87a8a8b715c429a545986ae05c41c95457a8ae2b441dc8a96a8af0f141db8c76a8ab51545f1872b1a01515638e871f1775514e993856491931cdc92288c90bed51463898564a39b1d848e6544f8ec20e4c8e6c34f239951362028426a8831d8c3ca8791259550e60458392a59709d402d84812872110421e808f02e2159437e87130e1e5104965544b915a2472a24c3dd23aa0b4aa23c2030439511606680991b65510e156822aa883473433c84e9055250f2a1fc427096150f607982d2a8770f141dc83c314d150e60248043096950de38785bf09d2078c2b2543586aa4ef2a19c78b232e1742a18c68d0ee150be1439407285b1bfc1d8542b8d66091430854298fd21fd2a13c835062d509639682f10ef6199c1d85423922e4692a10c25f23ed507e38c876ea69b1c8c9a6541d85ee0f5c1d6541b8d0e4fc2a0cc7d50fd9505e17183b5073d505604182daa82711e424f489da3ee2272a08c7310f11227644e8576a81f1a2c3b8540d8dd6194c2c0540b85c20d2aa04c92112261e2c3c486450dc64822a03c6990ef5501639893e6a8071cb48d154018d661d0c2238608a7ff11cc32153fd84361ca42f553fb8e461dba47ec72d0ef51e6e3cd88fd0ef54fe639988eca7ef0be412453f581c602ea9f9c21b0629160e28d8582a7e3106c2f653ef85e24ca48f651a5878646929f6c3770ea54fae2898584a7d3492433c53e7a41247ec3c453e5a6520ec29f1c6b327254f8632b8580a7bf027401b53dd8e8618429edc7430c154f662eb873b11d94f5e0d683b0a7ab0bc41d653d3851a0eba9e8c7250edd4f3e4568752a79b1fac09853cb8f9a24229e4c7c70fbd4f1e04680890af14f1638c933ca78719dc15d53c185d20e7a9dfc8390de94ef6135824c91fb197c33388fc8f371bdc37f879b0cde0eaa9ddc17b07254ee60418516a76f0bc419753b58fd21f0a9d9c0830af14ec6391933d23fa45c29d7c19924e94eb6242938ea75706642cc53a98d321e029d3c8ad108d4e9614383aa8b3312142cf8598a7470bc438a4305912622b44768539060a1d4a9d0c45d04ca4ab695684fea73f0dfc18b539d92361eec904539b8d0a1c8490453998b461e029cbc28723d94e5611282b6a30f146c8c35393888e138a9c5d38b0b9d4e4639e86b10f314e3e34d80c5096d4e3634683c50ed94e1e39588eca30f1c8c3b591870b02246c9c3538b916222bc3dd9175241219143c25389a2ea16049c3c6530f094e164548582a707184c9c0c56d0e9d4dfe8fd876ca6fb1db4944839ea6f7106c29a849b10fa22529bcc6b10e7a1844304826d0c854dde0a08566a6eb409c80f84c31e6d4dce1368246a6e314cc7c6536f8e464cf29b6c41d26d72144038536989e2106c8a053678e9e222e44588f6a6cb23ac48d480b9152202a9a9c41b26a54d8e3dd88f8a6c305fc2bc535f8e36185c3a8535d850e0ec29adc2790c814a2e3b5928aa6b31c642b8876b11f21d4a9abc7c5103e08da9aac617247b) (q (ReplayFast.packedGroup 6 0x19e2ab1c05700aa07d2ab0c1a32abf48c40d1955d076548c63899230aabb19dc145828d0c914f3e1e888b706ee4f3c48e550b8836542aaadc27902f60e52aacc7392431555e240850327c553aea7588f6aaab12142c955138f46544aaa9c1730af15546018822caa9f1f84402554d8ae24a2aaa5c69111f9552647b87528dc30f9c3a946df8dc2197c36f5547a41247f495055458d6a170c928554391424a82aa0d1af266d54fe90493630e9d428685083e3212954f60188246aa7716cc3d05539aa361aea918c59b092248c2a9bc4470e861582a9ac477099154ce92781a30cee0ecaa98c6230e9d4dc68a4937122c154be48e88ad0e9d54b62429224aa57068ca2955298f461deaa93c3d12431549613782d2aa4716fc0aa8562aa430bd48f78332aa3f486432a839c8a5f20d445688ed062e14bc3a9551d8ea2546e45688e0aa330b1c14f52f386fe4bcaa8bc2f7075548ae341922aaa2b126c27786d6aa271ab493255118e9a14d2a87d44b24314efea3b82e1277d543696888a6aa1717a424d887f118554261398230aa0f11b4215550585c21f32a81c377079a4ba496ad2d507e554063b1874129ff0bbc38a54fd8d421a0427b86baa9f709f41ce54f984f20e4aa72c2c129c953de383832c917322e446f545da8ba2472a7ac6230bd653c43a854f38c4617a2a78c8b911f153be17a813b065d53b615f82bb044a0a2401b54eba2ea1e12a74c72529cf0ef43b654e5842a0adaa71c18f26b94fbe3b393eea9c31c8c90454df8a1a145c07a84eca9bb0c4410e54db8246048438a54d988621f9643087e4a9af038405a87d310b6130c21844bb8a66041c09a44b38976199425954d585fa0a2c1d854d3889a0ffc099861d083949c613c9270a9a317d411c54cf82e209ac1ad8390904317d411c843710c22082a66c7f30285532e01d80e70f715326071803b009e041c3e454c58cce19dc25b54c382f603c493b5271804e00840bf9270a9830c8c09f54a388e618faa46c2190841505643087fc89d714cc1ff841c89cb139427553ad8d621e82986c7c5105e0b32946c5cb22c1497635b82daa42f0234a1c51c98202145a8cad19522c53f7625585169faf0224a0a4f258286005411b4c7d82020b6a557c61d026525c613a82da926b09648b646418b3e4eb230ec8510fe10fde86281b31ee50b2635b93390e7e1e7416483f701fe073428a846325190fde16483f7058e0b04932866d0cde197c39f879d267219048ac861d14b216a452e81c72449187630e82ba8c830fdc16382c124ca19bc32f933909ea13dc52c925d162913f642983f485930fdc932866f0cbe4ce4164864112e20fbc27e8279126a456435c916892e30b1c1609027239213d427b827314b2485c58a464185920fdc9c886b712e2409c81791c90b8a40ac239864092e30b241fb83ef225624d62e4911e89fb0fc487785c926190b261fb82c705961cfc3ce93390d6e143424a88e7059224d428a80f501f63cdc77c809309fa02da49ad02f08e2118c23790310ac240ac2b1852328b240043a68b490b522cba473c08d010a1452164c3f707e20fbc0fc93390d6e143416382cb05921cfc3ce88e70a2a118c237856328b24c342e390f691cf4e4435b80fb126a239c0498f10926b03ec07a8087092a1adc77480bb1eb61f4c25388631ea219047af845922da00344b88615083d239e07d8087092a013406587df0fba1f4405d8f21094e3c5c02087c708b2190479243f78e7e1e7499c86b707ee1434a5f849521925304860846f0a2a036407a80fb1e8a3c1c04980b509fb1f3c3ed80ca87ef1cfc3ce94c307ee13f481381d11eaa036c78d861d836a455a1fbc73f0f3a530c30e8aaf0d6e0b5414883cb24ca1a7449a84f70d02409c35f80fd11ce0b6c3df825104de09a41fc83f720a641cc18681c703a2080c10e8fcb1eaa20343d9c0990f652abe35b84f522b2409c2d480fd05b609d487781c703a207347e58f551f6202640ae948e926b1adc30e82d527224ce4a6192650cda19bc32f8935271e4ce458a49358d6e0b5449a80fd036a0b6c54ec26f057924d635b82d50522409c27d893505b6094413a827704de09a480090311fae3f741018051153a058c7b58aa5836e0af254ec03f05221f0c8b6880f1df2087c062861518f924d607c80f31df2528c79b461da7224ce4a6192650d3a19bc32f873f0f3a42e47f984f509fa13dc27d90c5036a3c1c86281b305763dcc30e8159039a3e8230ed0c50c3a06cc0d490991ee63f0c1e08109012a5234098461d955624d454e916d0b4618745578aa50e46488633f9220a987530c86485c92171530e0fd81f90d6e0b5414894c305b609d4a6285c921de0fb488f54c788a61f1aa62d0fd07da44aaa61c0f901e6530c8ac8f231eba13d427b94a38126528c06654c38b92171c78d8f5522ae455404980b30fa61f3c3fb87db019a16a4263914b0a9e3ec4474948f1f0a06b47e554c18ada171c7f980ff039a14542318562a97f040428a94bd811a0b6aa5dc67f0e4a52e61e1876ca4271d1c0aa9213249952de3328677056d12b634c84a58e5a1e021b5c4a5095a19e21b1c36b0e0e0d8aa5ac1652967041c0a152cb81de4b2a092c1250e2952c607a94af89b2035aa56c107026552ae098800f01650d7e1af83530e2952a640a87d6a01f1f4c059500da01a) (ReplayFast.packedGroup 6 0x348464c8ce9092e15c473f8e8308de4722690c5df085239dc4cd861b193633ac2b884971d0639fc2b4c17f0a6311bc2bc449993361774adb8d211a0e327469385310d3e11e42c38497093215a2654c8bf114d266e2ee899b2b6e106c6548bc98c2a328a4cdc6230c2e328420d8cf2859f177434c86fb0ef6332c96487810b46177c21486732bde1c440d780bf036e0ab419982cf1336241c5e495e507da3a3c73b89a70bce38324d3c5dd134d2f262ee8e531cce3824ac08313134f2f245e6861b1795266e6cf86fb0e220ccc48383ed1b35241e387871104ea0e5403a81710252489a167c6fb0e22332c15686990f0206dc19981af0bba1dec96485a30ce6178414882cf0daa241c4cd815702ce05841ca8d9a9337177c214899d25c257444cd8d951b5e368c6cb92b11b4d266e2ef8429133a4b84af886fb0e220ccc0fd8dd100a2266c1898e04933b577475584551d81266e2ee8051134e266c4ce86171c5d4b86af092e11c313746ae887c523ee20543f68dd1062604c400a821c9ba31bec38883331ba252941f68e09072a05fc70785331c2557d61899446abe357447478e0d1b3e39dc7118e7f2bc257740b092b18bce014410180eb25614b26368863899971a6437d87810b46177c21486732bde1c3c38885dd05760adc0d780bf036e57dc665959904e60cbc31f80790116489c1c9814f025136ce0b481611b51332eaf895f51c3a332c9648e671b5e09c46d94ccb8cd2055c0b4815b02c236a46c885790a9e11bc2a586db19954b2696483ef1b314b26ae88db3011a01dc0448271244e15e47198e591c3e04149648e5e9b671c3c38885e10df608b4181832f2bf204a491380752bf604240838db2abf704c43f387f307de0e4c6dd8337028557e61f783e328b238eaafbc6732bde1c3c38885dd0bc21bec02c91dd049647cc913832f06b604a2afad5d10bba17847478e371ca6375c6cf8e7704c603a4138957702c2042422c830302621fb48fb8051009e388c6e095f386b6092aaf8d5d10e22178437d836f02ce0cbc116930123e602340448251244e15e408283ed1d1e38dc6cf8e771c463a0c964c0e908b2014496455ef808e010c15e55ed81c657ae04a80b2abd31784a3f55e782f215e2ad8c0ed01be360a5edc6d1059e1b54ad84bd597b62f52af2d5e51b3e0c346ca55e5861e0c4470655b18bc219c46f58df91be637fc6fb874d2b62510c6a584b5092e2c7aad8cdef1bd61c4437d8de5065a0c34ad855e39cfe172c74155e184be096470255df808200fc70755dd88ba116475152af84064abaaead5d50f8524d60288934abb357446d38ea31abe38a40b0845901c65762aedc1612bb3014412c95d78f8e1f0c3e994ab8fd252aaaeac7e9026d574e2578428aba300f40208da2ab9f03cc16d4ccb8cd219c42718ccb1b59573601e932eab970c8cabb55c99d82172c76655c780a201346ba55c5813a035a70ece1d1c8e09547174e1d84c6096470e4ecb9d9637e46fe85c51bed3b2e7658ebb0b8e3afa765c5cb0b923b2aae1cda90b96369aae0c17f2b7f11942bc4da58ff20512665c5dd1b5e369c6cc8d970d72369426085f5199556f60428083072956ee045808d072956e602b811f244d56de2ee8cfb2b6b33b430a8cf4ab673234645861719112f6e30a8bdaab63179c5e655af8bba09e431f808b072955de2f09576ab5b398c3a68ec8ab5746c441855a99cba396424b8d52ab4f179c6f955a582b605126e2c053009e3712ad1c1712b431c0c38785dd0bbe159c2b284d50891034e06984e8ab3f1e543d64b9786fe2e5aacecdfb2b373af42e58ec8ab331784139822ca6871a1c20d9342ab2f3ab42998eceab2b37cc2998df8ab27177c213559190ba1f12ac7c7d1016556367678ec50b963802ac5c4a72b1311a42125587859e09e436c4a29808a28a2ac2c46901f612a428b55839cce0fc472355819c12179c72c557f9bf6398c1f88e429fbb03ec7ee557d81f6143aabdc1a1033a489aabbc27104594ade39485e7062949be6f58de50622364a934ce011cd60fc47254d8f84d20922514c119013e489a493c7a324d12166080851486c31ad42e1916a86531a8439892188603119c937405f809e017c794420f841e0c0202fc0531ea6363c02f944d1ea1017e1948f271b1e014c7a9854f1eae156c7ae836100a23cfc299892700be265402b85c70b8a3cdc7aa816f01fe023c8e882671e920c4479c405f8a663d74006800900ba017c181872d026a1fb4432841d092a171c2e28f5b1e6e3d542d280ff0a1e06a442c43299b1e014c7a9854f1eae0d840288f3f23f20ca41938f391e9251347a88a291ebe49be136926e94531d342f38a289b1f014c7a9854f1eae156c7ae84630b8a3d521b0c0531ea6153c1b0492b8c0e092a1b0d5771e6e05bc7ab80511e7e014c7a9805706c2363c3028f5f087e07347a7957b27763d241f2874d1e8a24ac95b4d8f80a23cfc0298f531b1e36342af81cd041e3d3c125957b84d209ac7a283e51e910d860288f3f00a63d4c6c78d8d06c2157aabbd5771ead157e2ab855f0e2955e6135824aaaef014c7a985c70ab63d728fcc16d23f155d61048228aae709a413b860eaae30bf414583aaaadf18449b98608aadb13dc27a8b14aad71a6c15e54f38e3653caab4c0f9020212d2ab3c1990b3e49d2ab2c6cd0d8e)))) (q (q (ReplayFast.packedGroup 6 0x564a4f4111821e044440585869caf04048dc4e058082115c8fb4dfd8132032a6e8cd9707ce39c26e6c3e907c638da6d6d1dd049136866d08e3707e2394a6d4cd5f0b9635826d0c3ed07de38ca6cbc3ed07c6395a6cac0a5244d364606e94749a4f377c2e58ddc87f319cc1fc4d218a36550a427ce5d0fdf172c72f4499abca382472983131b350fe615e95e905750cd635c8df6859f364c0b28df8802f1a6437d877b0f021c0c38786730bbe0a442d18429059e005c1fc8df3066a06b40db8dcf0576352c04a83c9016637dc06d86d5239214346b8846f08c6136c2b04335859e0fe46f780170d321bec3c085a10b461dec6c98499066a0c0c189830f1bca55dc6f544998bbe10a46f986730bba0a440c081af0576352c16092c91bfe0f246fb86d52392266c24c846f2b2a33ac3ebc61b19d10f2624b80e701750cd616783f91b261a6437d87810b46177c2148df30ef619cc2ee8dcf0372042405f83351bfe18e436792c91bee0adc6f484552bee09cc0768de70c7e014412a84731bf20594ae6433587f206e405f82cf0d321bec3c085a30bbe10a433995ef0ed21c3c3888335079204a4913862b80f201d42bc43c98cd219c438885dd0bc21bec02b81730a9e152c91385791bea37f40a9808d08de0e4c1258df709c60cbc6f384c10bea2e9219acdcf1b2637cc6f7870f0e221bec1488df92b2a0cd43f7884f07920e646f8862b244e04a43eb8de50666179c5d847d7855a37a41f58deb04e25162315c5dd141a281430b8a0687f30b3c34c86fb0f02168c33995ef0ef61c0c38787110bba17843b081a9036a06cc15e82bb04de0b0496495e901fa0c0c197836f02f64eec19b824905b62f6c3d186d518fa0f2ca2c81d5265601e42bc85df085218ac3eb87f50ff21fa469083f91ab63a8c6bf8ea9012a039c26287e1019934867558daf066a3b323ebc5df085234841fc8daf0fae3732690cda31b861f5e0848159028518ae2ef84291bc60fe46ec4017859e1a6437d87810b4619ccaf7877b0bba0a443e987cf0fd61f6c3eb8d27057a0aec13792c92bd2005c0d481b31bc6348431540178606349c2ef84290e22177437d8df31a96373c6ff81ad08b2364c1978d91014a35c406d8d95026e005caca849702fe15e42378df69b2b05640b28db51bf257042a58df5019e131c6fe4d919b2204c40ac95b91b6936460828107244e015c6da4d27835e06d46e747d78fa61fac16786990df61e043b48d27036a02fc0db8def1b2604243eb8deb120f0c3c0b181308faf060433995ef0fae55dc48382b68faf364c0848def0fae213c3e987eb0e221bec14883030666089c1e48131073205646f894591b69349e6938181059e1a6437d87810b4619ccaf7877b0bba0af415d8d4b0c5609bc96481b31a42359a693c1810f9e1f6c16786990df61e042d186732bde1dec2ee85e10162025415e82bb04de57a4964862b064606e49dd80fd04920b6c6908bdb0daa362c63e8ec101b603340ea84c51db1348607e93bb066e0dbc16087d30fee177c21487030e1e1c442ee85e10df61d8412482db0f462f6c63e83cb28b24cac1fc8d951b46276e0ac94b287f317744ed89230f7e0fe24edcccb1a42276c20d8a069a43185c9228a48999728949228a3298fb1c0c388836d25e2053c9914bdb8e061c440e881cb06d918ae34c867305760af4af485dd0df61dec137871126ba0b3c3c085a30bbe10a4af787030bc20cbca7781b3027a37ac6f783df1be20924315932301e60b6c3d192bb07b918ae33982bb057a09bc03c80730af22f6c16d42cf8d321bec3c085a30bbe10a42d086730ef617742f0829119964b2416782bd04de57a431581ad064631f47478dd71cee355c729804108b2038caf6816704ca1f4c3e380510492388a63ec6990ce60b3c15e8ccb2bd21bec3bd87810b461684137862b0646177c2148c7d07da396263ec2911996177434c86fb0ef64b2433982cf057a09bcaf487810b46168431581ad064631f468f4935926a1f4a68fc3ed1ccd31f602085dd0bc211641f68d531ba6038c04a82490166387c3e9805104b224d60fc87c68c570c0c2ee92c903ee177c21487110df60a440dc95d1065e060449a8d2718fa18ac6ad845907c63564a1a8d2101b20b6a315c5df085257443158da31a3e0f8c6d04d1f88b2038c3d685dd28b250d43ca8d911b2e36b4027815b04b245b424b8da70b8e47242378da88c57038c0c082c10bbe10a42ee81611a3e1f4c3e887eb0262002408383e31b2a266c22c84990c561f0a6cace9728b2370a68fc16101c6060416085df085202cc003800f012604c43f68d1f2b9e35fa68fc5dd1336116424c91f70c5718843158d1e98fb359c7558daf01c6365405d849718fa3b026cac1611b29349e2ee92c90bc20a4436a899d0492349c6b38eab1b5e3b04071849702c202ec6cac7d30fd604c408383e31b9a516474f4d27aba257640758d211a4e3894aed8da29a4f03ac69084971a4d34866a38d4f02c23482693c0eb1a4e351c6cb805104b207e48b64d278bba058400b8d4f1a43014412c91f70fda04c41f181071ab251646a4401781761f4c3f588630262002400b916d083e18a430c8ca2926b177496485df085217841488e8f1b3e39dc6ab845902c2038c69086d51cfe092424b89351c4534862ef84291cee0b042ee899b0932) (q (ReplayFast.packedGroup 6 0x3f8215fc17d0af10ad6239860682430ad433382be823b3dbc08e8f9d02423f8420b816f0066577484585332122226e2398578882f3dbc08e8f9d113617f40908fe102de105c0358105004a007c3e480d9011e11c4847892b81ce52bc780489b9c6e38e40b28163212241ec2a896368bfb00c40a9889a824300ccb24811d1f3a009400f85fd0242423c2388149011d226e0298051211a24ac82d412181d6172c8488473024117f67b78417010e03642fe908f024218062e5909082433dbc0b0811d1f3a38dc71c841702423dbc01e806b0062153c84685510a96014cb1b90950f7208b48f184c110d617bc21b45fd81b2020c043816100d6041407a8f41009a1f2426bc5330af2424220bc11d1f3a51bc846964d2116115c2a79090823b3dbc082802b023a4234233964d2116180422b84552122423cb1e8fe12c86226c0ac84572122007c0828455211e119cb1e8fe12c86472cb1f87f5005600c471b8e39082e3c048e985fd099e135c33c82ab045517f62338031006611242fe850f04560aac1b544178126105ab21c455211e056407a80fb1e823c0404984170fea569220bc0690fa21fa405a8417026558f60be80ff2c15180608e908d2c9a422c2338f6f02b2013c01e806b004a00c43009643010603643dc87c70fe61f4cb1e8fe12b6e03fc0788f01211e3d04adc9645852208aab21c159020a007c01891cb2c7e1fd43f49643045958fe0be8fe12c7b0414ad246018c024242a57c1b52125226ea578f408c0b020cadb80ff1e02125c8474601823a4234b26908b08ce3dbc0ac8141020a00c4116830305ea12ec3f387f30c02478c302932102851806018822d08ce38dc71c863f0c0258fa08ecf6f0066226c848811d2c91477e073908e823b0564018811d020a477ab1dc7f30289226ea37889b1ede11ccb26908b2c76583619b8141004a007c01880d92c1a023ab1dc3ff066e05640278141007a01ac01887b910d658ecb1e824b07264c82b1ec5ef086958ee19b81412c1b05fc1239320a8df1134b26908a91373dbc0ac889b2122593484583ff08e60414a378143291b505421a489b806200ccb2494b50fea1fa40ac811d89760c0c116406b823a41ec12b905b04a200c41248033023a41ec13290972bba422c12b905b0c0a42341ff85ef2c763e74037806b020a10d443087fd0289181e0be95b6872315dca50889a823b04747b786072c7a0c0c1c8908d291a58ec7ce82510066577484596452c2e424208ec6072c7a0bd4a468251006238dc71c811d064e583438a905b0c06092ab22c06b097614cc3f387ed10d62194b23563da91a0e32495c6050495181ea4682510062425c12c963c8723523412880311c6e38e4b2290912c9e0e447b793bb071a3f8418182f51256425c12c905b0496181c2938714925758ec7ce806b020a00ccaee908b09761f9c3f995a48723523412880311c6e38e40bb91ef07225834495905aac9f52341c686fd0dee38dc71c8325206e094c12f905b0602425ab22d48d04a2585aa46d645206e094c12f905b212e0c04a46564b82fe583aa46d08d2c8a40dc12f9097066e58ec7ce806f00d609440828033291a11cc0a187f9084e21bc84583ff28de10d2a46d08d291a4242b23c06f04a20ffc2188435083a17bc278863f08e2423aa46c1052c763e7419b806b02861fd441187e92c8a40dc12f90972c96593484583ff2c8e01bc03584bb0a665232b26c0332bb9592eb22903704a6416c1ae825f212e58ec7ce806b006638dc71c83032a420c9c7b784bb2c9159163a39644ac93577484556479ede05dcb0756459c7238dc2938325006209441165643860604c2b1fc527064958ee0a782512c7e41ec0b8963b07155906012801f08d24ad2b1fc2510062095cb1ec24720b558eeb1d82511c6e38e4b1e835b0e8a416cb1b8253206d58f60b8825107254f369e687deac770944018963b212e0964132905b2be641eab1dc303022e3dbc037806b04a2041431f846708e211cc236908d211e42448458533026a1fb443284eb092e424c78081b52c73172c7f05637824600c4192822cac6b092c82d56338a6610948455631880a1184212562f8952143ab16c1b3212558ae0738497016958a604a80b4ac4f1cfcb12c5bd2a85588e2278430ac4309e4047561f8cca13b2b0ec0db092e1314a45561b88d6023ab0cc09301b60332b0bc17f0725585625e84d9211a0d661ff8430869f0d641a78714ac2709cc8e556118e821e72b07c2790729583612b825320f60c8c81b54c780a6531ab05c01f004a023ab04c01d0046023a192c325063a1c52a55c7d12955581e0419605810e15e2b01c46f01fe143ab00c407084957fe2578424abfb014c1ff936cabf709e431f55f9827e0c7c1938714abe31acc30554a5895210aa051c1612949028605080a30cf1578626280ccabbb11b4213557584ce55d2aedc4c301991f2601e87c8abb300f40b2845b0f9157361ff85f5086556e60498497016d56de02180f7011d134e26984dd0cf156062378516aa871ad43d054b38e321db23c3c3cf04fa1e1a99cc5bd26711386204842889bf137c2708678a95302e4a549446a93f04241888130a86b0a6405b52b18106022c28a86930a1d477602884530bea1f1440f823aa373021c0428427006a08b274fc03f02be013c22f94208443094c10182209017) (ReplayFast.packedGroup 6 0x424a09cc11d000a423c00f90910272422c08b8f9d23963f840ad804f00d6041407185fd9c0a369200fc025003e05e4237808e82730014847811d08d204e4b054005a3963f8408e81171f3a01ac0828033125651bc780949d0082422c00280ef0c02009400f81792c350016a4e800528e2425c019811d1256472c7f080eb022e3e740ad81191f8204140188f410c0a4234a4884c30fbe216c3fb84330bfa050a302d49d0082422c0198461084a5274020908b020a01ac08e81171f3a472c7f08033125651bc3028f00a93b00cc08e892b23963f8407581171f3a056c027806b020a478aa4dc465011d524604c95daa8e300cc08e892b23963f8407581171f3a056c027806b020a478c01980412c9124ae225892aa8df00ec075815b009e478eb1d87b89257115449551cbac5a04722fec3370bf9052624a962882470d6c1c9411d82a2052484881231ede04147ce811d211614cca4e411d9f3a047484b81492122048c7b7810523963f84a4e845f23c6013c01e806b020a11a484780eb0f7247dc3f987ed028604c41b883032b7641ea8f1d093006658cc25385cb211d472e8e5908d08c200cc21351df894e424a8e5cf9d009e047484b81492122117c0918f6f00d6041401991cb296a1fd43f987e90266424c0da8f012996423c23484a72c65472e7b7811d212e048c0a490911f3a013c22f803d00d600c419b85fd23963c048ef8f4123c6423c26180e1086e4c864308070a3c700cc23484a90849477e7ce91df20b60d0c0e89088a3bf0cdca9e51cb80620cdc12391caa3a7526c3dc51cb866e3e74027811d212e0524848845f02463dbc01e806b020a4c848f196410716423c18180e7265d17f62f785f52c690ad624a80b4829317f484781491fc20ad484685470b9242522fec2b5211a00aca588149056a42342328123023a425c012801f0bfa023c7f08f4101ba01347b781731f3a00cc232803d00d60414ad287f923ee1164495c427211517f604195be86031adc28642b58246047484b8f6f007a01ac15a908f08de0c047ce811f02e63f04b0580d901ea531c7a087df28ce131c2fe430180563dbc0a48fe1056a423c2378123020a009400f80311c6e38e418080d901c6583406e808f1e02050c7a0817f0fea41ec3f4813106060c4481b91d304520aac26995c486033dbc08e909708a6014c091803d00d60c0215ac11d212e114c02981491fc2048c7b7803d00d6041407587b90fe624ac15a8f9c925705247f085c90bfb152c84a43018f721fcc08282b582860cdc029806b023a425c22981231ede00f48fb87ed020a04c41818371260a41ea0a4c123023a425c7b7806b004a007c0be8301211e11740a48f9d009e0ad484685fd2b6e023c78080d901e2532c7a087db098652422fec46b211624ac01e806b298e1f4c84981b503523c047e080952c550ad60a48f9d009e047484b8301211e11740be812300d6009400f84652b6e023c78080d901e2532c7a087db0126151caf09094829351bc08f8fc1023a425c180908f02fa048c7b7803d00d6009400f80330292422c23595b7011e3c0406c8095298e1f4c05a814b892a10920a4c053023e3f0422e803d00d652bc780809501ce4b14b154123823a425c7b7803100da05840ac816502c63f847ce909120f6047c0918fc102923c0404a82b52116153c84683ff0296423c180c46f2c790ad6019846b084d052e71b8e39092e58ac3e98863083e179c81b822d0aa20c920a4cf6f02c21b2208ecf6f004a052c08e816102ca3f8415a9090823b047481b8f6f02924244239857908e601ac082803102e605fc7ce907b062204c43f38817060217f419b82468bfb041420bc131299a1f9a180d05b264251c20a4c14b0bfa3dbc0358105003e00cc20b81330fce1fb440b886523be052424a86052116115c70284eb083a423400c846723960c0431f905b0bde08ec8f18fe101ba03ac7a0908f09b257128f1c16f02f64c820a4cf6f0bfa052c0198417020a01ac0a4908f2bb203ac364d4af1fc1052608e814b1ede17f4019841723be00ac06394b7020a04cc3f6806b004a007c01884712c16478c8458e050d92052432186cf0ef6424c0da81af1fc203747a095c509b619242d24149a9ae0524a6146c988e21b2432154d78dfe1bf40b781a70251530e0c581bc82931bfc37e81af029204a28f1c0330849477e035810501b203ecaec908e8c0b12bc84944178a66422c849846d2bfd052e7b785fd1e02478c20b909102ca052c0358105089611c48ef87c882973c048f181051ede105c848816502661f9c3f986052c16052c0a28f9c8c0b04140b281330fda17f4035803301b25764702908f2116190c2858424882f17f40358105004a007c0198473084e422c3028f9d02b204cc3f387f32c7e023c06c87c908aa423cb1e84168c0b11cc2fe806b020a009400f8173011e036430287c9089a51be2a7908c8c0b047c7e08095003e11cc0128173011e01b40b08fe12c7a1814078908f1e82153c84683ff29ad478e2fe811d206e3dbc01e806b020a009401991e321220594299908b212611b42128495094e423c073845b23ee1f0c3f687d1026202d4188809320f63d04a6196388bfb013c2fe8f9ca3c7047481b8f6f08e6478caa98f9ca3c7056408291e302620c0c188964b20f5478e23981050fce1fcc15f8417ab4a))) (q (ReplayFast.packedGroup 6 0xa149ca56b3879e0f3460c56b18e7245d48d892190caa4a1a9bed2ff121246c48ba87210d0a4df41d086ed0caa4862b57c7310e723052b56c6850e4217aa919c6232ce90bd638982f52466166ab55c7310e32215442987bb22ea51243b6452b8a5246cc2ca85970a56124401b45298a52123c2c956a9890a0314b53c69b097159d639a9674a43b121490e56a5808e01fc022807d07260caab51d461065959ee01b805b2cf55a8601a840d2cf55a7e1128212ad3b063cb4dc2f126b95a66311945da8ba0ca245ec691117a1bdc3bd569784f2190ab4ac3b5043653ecad592f2ad270dc41e690ccaa33086c13e9518ad230ee43b6890923620f3c39c92870caa4dfab38c9090caa59c2a8bc2872a2d55ae39486232d1151fe34d956b28fe0aeab47c5a70f315476a8e86bcad1b06442cd568ba8960ca29bfd37f243153ee17183bb29f51f5e31187d6ad130dcc39a87508223148408851ab8b7e46aa9f2c76727c923563ad88d4a73b19fc9ce56798cfe59e2a52c46f29490e460b28390abfb1134afe54a984a652a28eec25923b957e60bb95f8a79f1cc49e755f78cc257da410c45310414ca63b39328a43f19fc90f4787876e1e1aa37c10f28dd53260ad94c8ad0f09e4a5154858c9e52129a9c72726a559ee358967aaab31a84aac563d88d258f295ac0572569527e0b1949ea9230384a48543581ca50d2af0c0e12bc1573622c95ccad0b057c0a255b981c256e2afac2532be9561e34a95869ba30dbc6e8568382c204caa45c0db291513ae22884ea8977057c25d54d184b25342a6ec25d29b94d7e399935e8807176420142078bb6081a3e5c5db0f95599e39e9666accb03e4b32565b84e6596ab40c279260959fe2368424a88f094ca2354f38cfa53ca1fcc66107f153060bb94c0a8571d14a15544384de510a9a5c737269523be39b88ee91d3056447445f78e6e17da472c73f11c922f635688bca02f03cc80b405f809a017aa26c4612899571607795c486c30f6c1b0567d88d6564a9d6c73d27594c5e2319316a667082499951f588c247d28f2c04723c959ee39e956e91ab175c46a9244a73b4e74aac563785ea58da94cc4872532064c1d85679a6fe5562b3bc84b1152161ab3ac3770ea14bce38f92f2ace707fc0fe808eace346c41ce566f890a167c2cb45858b5e1612b36d297074559ae2c285130f19520e322864d290559a63a28610accf17049d652a384ea4a8ab32c26f055a0b72b31c26f0451598623886d32cbf09dc321565d91d620f41a4565b88da18fab2cc08d010e0ab4a21802d018d595e027815f0f8d5956046808705a5594e12c85e72ca3080c10f40a981e6035c80b80a8ac9f16fc2b1564d8cca13a2b24c2751fae0e4ab23c6950db5590e02088630f8e003420e56418cde19dc276563f8cbe19bc15b563d809203ec254808f0052109272bc0f501ad049e07d8126815b09dc72b40ab815a02ac33c563b81fe145ab1cc4a92c6158de179803685af040416b5635806a08aab19c4052b1558b626d961b81ea143ab0ac6af09021a4c33c560d8d1611e424d52b582de4ad2b05c73f25b54e8e3b393a2aa070edca8155ff85e60bd492455db8b461292aecd35d23aa56fe0ca95b78326489aa9ec4770935535e2b887530dd614d290fc2c7271a487c35f54cd88c61122a65c7db0fe603340078142a9871ad43588b2aa9630f549ea54afa74a1a6437f8780a95b47b439694a78cce1e02a4ec9230f1551d696885eca8e3148c2d98592a47f086c81b51df8b6a48fa8e9c5bb0f39472e0c487ff0fcd24ae0e381d50b2d1b2622a83ff098210c2302c1592959135e3e89628824f12a406341258fbe032a002c00502a23e72035c1270249007e0498604800b007c7f080052c5a3dba002c4d72122057c0358105000a04cc3f387f30d910016002808d006614ccb1991df21151b2626b909102be04140a2460581b602d22fec08d0af101ae847806b02be424426bd3c7000901ae0358f6f003e58b47f04139855619e208ec4c12c4501ae01e804f00d600cc26b8139023a47dc845845d2bba425a09cc0e71e021b2400fc04f00d600cc0ad801f1f8204647b7803d0272423c075892b23a5135e3fc88e88273007c7e081191ede056c08295a50fea1fa409985fd000a022404684d6803f0414ad287f910de007c7a08139211e181403491cb2c2a17f62fe908aa3970014042802b01ad18de10182368c0b04e4847804f02b60414ad287f9003e3d04002808d00d600cc2fe908b008247dc2268459211a425c26c84490c6e239a2fed093000a023401994a68273013c0ad81052b4a1fe43fa87d1000a0234035803301d6424c08e908b2bfe3c040a48424823b010422a91f6803f0374a3a84bd020a56943fc87e10fea1f440ad804f000a0214046806b0c02425400f908d0a8e42442e58e05211e422c84984a70a1d007e04c8085011a5244847850f092a02d478084ab2125001603581050066047408b8f9d009e472c7f0815b000a423c09c8f4101ba17f4848801f01f63c0401d8605211a56943fc91f7089a422cac590928c0b472c7f0811d02323f042fe909102723d0408b8f9d0a8e4254300c09901ba056ca3a85a9291d17f68e58fe102723d0406e8005211e047408b8f9d02b6013c03581050066424cac585fd211504e6002908f023a03d409c8f01036e) (q (ReplayFast.packedGroup 6 0xd845c256e385de44361ed921492e32f9c3d78971230a15c400b871d09ee4ecc88b872d2a0214648868c6322a3106c9a094f2a21b15c427b910d222f56f4add97870a2e445a886c4f70ae2005c396950109c20d84286978b221a173420d978497cf1ebc8c285710e3a45446218c3f17ce146c39a83770ea623e44488539188204ac38e85d529ea5b0c10a82df06165e0a8a8d18517d715c438e915103025b8c1bb8bef17d65d045f6851b1186106c44b8534adc715c438e97290d0213dcb7181f72f0223fcb9e9750af031d5c3a986230e6a2fb2b9ec4790a3623fc47c887d11221274b9e8538a35f46bc8b853b3a1a643445c6d58108de4eca4b8d185171a25c4bc057958b524be2bc9c3db2ccd5e46309940092e325c46218c3f188215c428d86230cfa22ccbc7c361187a13d42d485cc91671c7445a88b325a2224c45685eb0a721d5c10a831102560dbc1958b8292e315c44b8978d98da31949a985a906c231424b8c57109ee0f6c1b0850d12e25e2e45a978b2ea125c62e985cd03ee0f8c1f785a7213607c407983ed12e24372bc5c51b116a22c4968923529e64b5cbc2c5a9189d5e068c287af0e3a5e046218c3f17ce31042b8851b0e6a0ddc2ea923329ea23e410a88912d8614e416f830b02565e0e5c1872d06655e062b897812f065ca638e8c6d17de106c39a875318ca23e428d9728af072bacb828b08af030ddc1f696e317dd5dfe090970d836e0caab71c5710e3a13dc2e988b511664b44456974127db1cd49f653538a364d4a8a8d77f17da5b8c5f74b8daf0206048c28361171a310c61f8c3d09ea16a4b864b8daf0246141b0850d031a0f6c3d7978522a206a45c6570daa825c325c6c3db2f1a5e0c1ef837f07da2e3427b9010af070d841ed97832f1603cc06b578d86c256f406b978b87b605542e081f2a2a31a643c086ff0ae25e248a884f709e23142bc4d2152f0f56ec9b057858e82005c39684ad05de54040d68333008e08941ed818d25e24c9ab71d6e317d55e068c281812f022baabc1cff707c20f8c7ef578196025dfe1bb87352efe146c632970518c55dfe38e85710ea623e491a88912de214d420d8c62a30b063c1ec9184aefb01cc01b46a78bae1a9c23d865caef7054c2938128aa2348f420d9510a7f3175c9fc52bb8e8e4aeab5dc617194d56de38182f707aa5aec0cf92f12b6d5de63a39328aeef05c493e5775831e4f52bb9c2f52ee319c438a42f585e60bd2bb7c12b03755db63598608aed758dc38a46f18cb21bc41ce57698916165a841d73921055d9e2f3841eaecb0bc41d8576388ba1f1a442c1a32d751ece3d98884aec34a249c6575f859a20b43fc53d985d24f62baec371062d5d6e10a82c104f60adabacc05900b6184240ec237103a1fe2babc37f06ee2deab86c51b2e195d56074930cae735ce484f57538302161a9ecd3d916b55d4663192d129e55b5620996d4a02b0f941f89014ae9f0424098574d807a010429e574b8c265d1aba4c61b0e661d42ba3cb032e8b5004585574385aa424aba0cbe729e62fb2b9fd33f0bd95cf609580b103715cee0958538ae730f9c7f65737a89a12ca9e0c3cd27815c461da837f079a5c441f957358bae1a9c32e57338a461c5217dc2fb006d5afe13e83b5053e4bf4979522bad7e48aa307c7450c1d0e862c3865b07415c6e38e971aae431a8cb9057318cb60e8aa79c41b29e55cbe1da92f2ae5b109c259572b8d2e576ab94c8910a695c9e0448642ae4b13bc25857238d06086c31194f50bd61bb4975572189e61aea45cc6a30c4619f420d84f329e622e435d566dacda5bc296ac3b725aa53eab8fc27b250d5c56b8a96f0ae3b184cb3a56b78c165adc3085693876a5a4ab62c69f0c365b12b8dc5d70e665b0ab4fc2f32d3d5c66358873d0c155c5e08c813eae2b1d7c45288ab11da4a3cb89c65907495c4639a83b505c60dfc3af885710aa14bc8c88659250d14be38e852eae1f11ac212570d88f6161ab4fc2852d3d5c2e332867705795c261639502ae0f011c0218120ae0b1c7420d923329e253cab77c5d50ebe0ba4b77570390aa0fcab3fc4092cfd5c06311922aadff0fbc1f09014a39f1a4c8e756fd8e864b62b7dc0f9018d5be6347865cadef089415e52638d46498ab60c08501060e4a61bd6c117c20dc461b56c186ee5b02918d55d24620ec2b7ac3c106fe41ea694cd3d1a52185c6994d378c4634dab79c3b30cde19dc3d087050b355ba6393841b2dd25bc628d96f0a66b4b4443e9334a9eb19f4a7a56f188f2161a7fbd0cd20fa0fbc7fb56ef8e6a510491956ed907623da8dcc8c704de599416d91b9020212cab75c7cd11755ba6a8685ecadcf197c33684b0880f101c21456e584ea0e4ab71c7270cfa188c28d841b08f217a4a868586a94f529c1d856e190662152b68d6d114cd5b3eb678be306e230e2b6fc179027d5b7602d8445006d48fe1e0923eadb709ac12456d98cda166ab6bc6151a755b5627784b2ada709dc16e56d1858e2d92871c61b1a493dde8788f770a66438ab67c37f06ee2e02b66c51b0b0d5b2e0c783aead9342441f18fea8bf31ccc34f861b0bf2222c3a856c78d060a8ab62d22b2a3659d2b61c75d0a3623aab60c37f16fd5afea8d874ead7b03cc16e56bb85ee0f541d956b987a25562b5bc4670c855ad6825829d1e2553de37b94f6a72b) (ReplayFast.packedGroup 6 0x1df49398780a45f48bc8b855158d0e106c23c86ad0d22249c2d39171114e4b4443e95152479541ea83842b08d21b5aa8ac6132a295bce4549170addf0ee489456919f16457c2999146acdf1a5c2d187810dfe538aaa0c5af25f14f86476923527c1541635785030db54ece28d83770e621d6c38e96c32cba23e411993b32ce91bd63ad86f4a90b520cb4846f18ebe464437848ef8a264a82297c3cf0e621d6c1bf82e3076a23bc2978847908e521237ac8ef0dea23b49479485923a547a477c6592909222e30b935f111623ba0f9c1f303de029406b54f5a24a444c2998f7ea4af495c89554b1831e52c2a5ec46d2b25495e92b90fc9b5b0af41048daca95f57140f6545f8b762ffaa20c0872979474e3a083db23a550762e0879ca767184c96c516f833245ba9d3c5b324c94d163a083db25b54bce2dd83d903465bca378c6f111d54bb639f85c124a14a662dd91f3832259ba8dcc71d28be4fb28aec50318eb120425a4c6d8a0612049c74c1f85e20a1caec88c7044a4a625ffc3db22d52fbe234842a97db0f6c2e0916a92070ddc1e6890327d92e2e2d493452f29240e48187bf07e9105e0838159082d2b1e9e093a727d92a169a2858291431ebc4508a850d2e576c5638b8b27662b8c5f68b47161a2984b9e8b512f2a086c452883525e52fb61da83c115292e2e2b88ac70e821a5caed85a3018a2fb4571837f17160ed45ccd1212f0e43525c5c57118da2e2c309861717fe31d2563c6972bb6168c1c697570ae2307c5638bef076a4352563c5710d2e576cbab838d0b465d0447c8b99158e31061e090d4958f1c745438abf158e1cd417085d52d852fbe38e8c6d17de31942ea875d0a36238260fc5712eae1c745e08b7b17964fb45c588f90c26185c91a8bd32f2a50045d348e191c24fb2542ca85183e2d0c620913389ea16a4aa09794983f307c54250f1876e29c260fc6230ae21ebc34b95db0b46307c5c54c7f88ea5c9260fc5710d2e576c2d187810dfe0f6cb77978907be44ca5ffc6b1222e182ca2691f32e1612e25f6c3d7295d2e2e5f695bb2f0e5a5c8ae4abb86fe307a542c7af0d2e576c2d1838d150a15c45c58abb18362dd4311837f17d92aee34b95db0b461c74b8493ed11f220cc5ff8bbd15760ed4b889477018a0b0410a812097ff0ddc3118bec971715c41c6871d0a362e2c5ff837f17da188c57a4bff8e3a0e342b8851b17162b5a5f6cbff21e12e2e1bb8e61267d2a163d7871d150a1a5caed8af315c22d0c1bb87350c464bb4a7a8b0714ba085414388c6950b1ebc34b85a30f021ebc34b95db0b461bdc1c68b8b0ae22b5c1bf90f121aa0f0463f8bed17322a125c5c51b0eba15c438e837727da398487888f911ee48d44599795171631fe3118bffa1f2226c239972697172e2caa28ba29733497c14391b891c323dc459c7352a0922863d788b3114223846498c9b0ae2146c38e85d5267e2ffc1ed836118fe5e544528893115a14e4095944106de0dfc5cc872d283951069af966719414cfe3af82e90e6a51049f648e19166238458c51178d621822470c8e10ae21ebc99f911706fe2b6a88bcadb076a0d84ab69116addf1bfc3ba978922414cfe28d85710e5a0bbc58d871d0c4619f4b77875706de0cb499f832eaddf23fc47c92d1112217ac29c821502560cca470c51b0e3a2c6cb778aec91432284470575188d610aa470c8b311c22d1a46cc8d92a7923862b8940311c25cf61b08b2c91c32be42b8871d079a0ba439a837711c25c8e0c181850a361c741e682e90e6a4fb447c88f711225b0c41d974d0a7217642ed83490696014450dc7b502b2286ab8ac8bf11695c1628c973aa9e7310457a522b8d3e186c399922aa83b0bbc1974beb8b821e82450c8a1168625c62b8871d29e6188c4b892d10dd623fc3a748a189ee15c428d88a112e216a45f58c4186c22ca25f5c71d0ae231049f6851b12e22bd2470c51b2e2922ce45988e1160222cc4708beb1619500e27885a911412fae45988e1160e13dc2b888b311c222842d48beb06c22c0a5f5c8b311c22faa450c8a122e1238647093b3831e50725fdc17d113523863d788e10ae21c745fd8bff1926326c39a83770baa1d4c47c96c305c25b8c5cc4bfb963215c438e851b27660dbc1bf837716de29fc5fd872d05e24edc3418623065a4cfe09582150a724cfc2f553b38a3615c438e93b314fe2fec34186230eae23fc47c92d1112217ac9fe8539042a2dbc0959402a767146c3ae85710e3a1cd43a988f911ee48d41ec818f075a0ebc16f87070cde1f343d086570b4e160260fc3c12e4523863d785710e3a4ecc4708c1f157e341439a83770d1e106c3a988ff11f24b4444893f10a7e085410d812b28062f02470c4f72e0a1a045418c1b058e53cc311886911c21b0ab82d70516854ece2b8871d27665cf447c97412dc65d5aba0c71d0ea61cd4399915118595cf628d9235112245c429a85a908363314b94c3d92c4d4ece2b8851b0e3a25c462093b306fe0ddc5bb96e387b25dd29d9c71d0ea65d2439a8c2722a30f64b334c4189ee1a0423c851b11fe23e4480887d246a22443de849d2de214e42e980b1030204ac0fb81b897cf1cfc2b049718e3a4542459d1850ae22f9c4b88c43187e146cbc78c410c4619f44595117a22e4eca4b8cbe7230a15c4bc6897106de0dfcb718b8b1172))))) (q (q (q (ReplayFast.packedGroup 6 0x23e48c892e9074a164c1da834d0b2e168499c85b7958a5fcc5e34597866e0ba439a8377079a602c47c83a5069a168445087ac8b270e941748735079a0ddcc0588f710760d2c47c91910ae21c744818ac7073a056c140948e869b164c2d8834c8b27464438e875f0f5a228424585b70b26165c28c81812e2623aa1d2d80b11f215c41bb871d0e6a0ba4b9197ce869b1dfc3be86990e5a0e3486d83b521e104561d2871d069a045494985a707a61cd490c864f248a0ba4bff85710c5a0ddcc05933f11ee146441d834b02822e565a28a038e865fa2476d7f3178118b608a83a52ffe0d341e9873530050e961d2834d07a61cd408a92190d521a74922929305d20ddc39a85ab19c21d0c2238cdf0c221c6c119971d2dda0d22290c5ab19c50e961a6811525260f4c39a92190d5216ac65a434da33a52141d2834d0e3a0f4c39a811524321aa434e864f248a0ca417483770c5a14841e982e90ebe3454699851b27ba5972290c2e907a6045492287352432193c1a683a516ba14845a5462d9986333c66a85218e864eca1d2d485069a1c7408a92930b4e0f4c39a92190c9e1954174980b0ae223e499f91910a320e940c0859b09165f8228fd4f12fe90d36a428b3e846b4b3c9044115923a22b4c05891b23224ba452d980d0d32246c91a81152f3e576c11a86e50e361c7464497ed19bd08d648e88ad30162474456980d022a5e7c3c1869911fa1eb439a891f2bb60ddc9f696750c2620fc1e982e9069208cc5ca82590696057c22f86b706060a441a689210f7a246c8c892d10ebe16ac476966b0a3e14840c281450ff61fd43fc881510ba511c11a935f0c5a5bf4645423584b2280c11a4b9599be4d7cb7e8ce0822b603434c891b246a045438b86e50e3a1c7c9cc8781172a1684bf68bae822b0cdc1c6891b07a61e0c39a82e9072e2ef41bb8e55123a22b4b3a883f07a60ba439a8377069209641a593ed02be117c1a689230f7e246c8c8883515be0ed4a0b83f307ea1bd418b811501d21f225dec91d115a20fc1e9873505d20ddcb3a83490c2608ccb588e050a5e2ef4919935f177e2f02702c91d115a0a44ab58e05175d60161da8314ad63247441f83d305d21cd41bb8349046622b4c068699052216843bf87810dee59d430987830f5a1adc96c980b06ee5ac49af8e0517655ac65d88e05876a5ac2316c6870bda38140fd9804846b08d4316580db01a52161dc9484b01f0a141234e55ad860f7472a580d923a22b4c058b3ea3031c748c0580b8ae21c749f658098d5e139a8c1d1832801601e27b86810d7d5be635496f8995713d465551a78b5a469aa9ac4f12a69601627c85d0a89323e447b87bb22ea51229f4c6af27d10d36028804f0699600e90c98018d522c9a11ac2350f695ffe39a871d2ff15ff6396877caff70c4c29f55378b7e54dab44c71f2d115fe6174875f0b56146c476556b99be55ac5d755318e3654c2bfbc8ad108d5f962d69258a7bb08cc9ee48efafca16bc477566b874a195432d966aafeb1c6c34385eaafe71a6447e57c7888e5f1abf8c45f0f8d5fbe1bb834aa90b1cd4a424135a76a04d2a42c71929095fb62d592d6977f5bf45df56b18e6a0f4c17486f5108e22b441f83772d6259d41a5834910a6096408983f307ea5694074975eae3b16ac6708cb52e3a5002bf5c5ad23155fa6223856aafcf16b427a85cca7bb111c9ee57e58d5216bc3c647798b2a165c37e8778a90b0ba41e99484afc7199433686d8855f0a9c1578678afc31aa4598460d8d56183231ac6350e861aac21f86088b3b1a5c2ce877ea8170dcca0557df850e0b4abeed48326fd5f6e095832aafb347ec9cd57258d6653543a19724afa70094be957d78d2a1b628ddd1bb073959e63509678afab0ebc33792ecafa701d409f57d184ea479a9ccc69727315f3e91a851b0b0e195cb6153cb8baa4f2c9cd57cd88821042be5c05700aa07aaa13d427121d5f262bc8566af8f1d0c2da85230ad6158430497c5829a226abe1c4710a1d4e76350939c91db4a4c9f0891d0c9e23b2be0d1ed0cce23f2b7cc4772df14d5638e9354aabf068c2da955eaf6b05543a386fd0dfe5ed2bdfc73111ad5ef639693eea7c31d743c2891d27c2246abddc5dd0c723b7a973d2e726255db63a2976caf730b8c18c57b7a64e159aad5c2e304fa086c1d195ab06315ed6bd59214af6723b44528580af6346c445d5471aa7619b4a3857af8b6206a48c757ad8cde0aeaaaac59f2aa95126a249208aa3f45d48d8951e832f065c248859aa70750049c195368bf71a942fd57ab8aca57042b556a98b3e5aa29a6c3bf26995ea63a09780af4f06649ae42fb8e8e148c0aa85b50ac90be617c82faaf4b064494457a3880e13842cd579da74e0644bce4845879e21129f8c68727e15e8633b848f092257bc01b579f8b4212b2bcec66d2f1d5e6e39f87148f0f1e1c41252898b6a466a46dd28911b5521e3479486af3311a427157978f5e1e62bc0c79d2f021e82bc7c5230b66166abc6c1992eca19dc927578b808e011419954878d5211dca4357898f021994a38578586fe4b52bc1d1b129f554ee39f953aaf031ab43d753f186de106c38e886911264fc491e82150e9a0cac095853eaeaf5e1c86d5741869605042b2573d888e1d0c359956eae4b111cab748d58d4a23529a8d3510f115c463a193e4a4e7) (ReplayFast.packedGroup 6 0x243c456890922ea15c4350921907961c5c3a9836f0dfe485460f467bad6e1cc45aa96ed0cf61c5c37d8b510d565fec9b793fb271a2d0c58d8a5f243a5fa2bfdc7172d6e1cc45aa8571121e22b43a9890922ea19ec37e97fb0b4e16b4be28b28aff71cc49c583e70f114e0e38b86fd2705090e30886092ade090c32157f588ce09cc32157cfa8021b3c9f157c5a80254dcbe28a02ad6f5adc5aa97cf27f62d54bf4c3b916115f3e48788ad16ae19ecbe786b117fe25b2be7c5c116ad5adeb718b56a69b4ccc11396b691b7236c9a657c78b4e5e722fdc05300a217eabd4c03d008214fabd0c4410ad55e7637f86fd03320ec433b859aaf1316ec92852f7a5ee1f9a33dcb550e2e19ec5a78b570e661a94bb3978915ea52c45845789879e0ee490c91fb27f55d9ec0583d1289119ee33d8b4eaec3065c585467b8e5a1bdc33d95b58b820f6cbc0467b8cf6307e48788ad12db602c57a467b8e2e2d542b8953f26de48249c6876f0cf65a941dc8b5112da2c6c52f8b090d5a307aa9fc7330cfe186ca9f4b558e5a2d52679c6a90b5e1e12675cceb19f6185c67947d78fae56d2ba0c61b0c2a34b2ac8cc6918be31c49a98c468c6356443185409a2e25434949538b8e4615c4398938aa437486ca04878911521bacbf6572789863ec2b10c4712c4153c61bf871f0ea111f623e847f29e15c960c89452ae470f6cbd4561187b65842b8ec7bb27355c6e3988784ae2716d4aaa56fd8e6a0ddc4878909107e22b492d93ed254215b43799740a9bf11a4a6f56ed8b56461a475c2e10e5623aab58c5ab245d5a262d5878b0ed6246ab35c17d011e119423784e4aa4f1ce4a93565d84d2576e1068246a55f094c9574f258fee206c79255b78126032aab5c46b0092015407992a2aacf080c8ee553da1823dcc29990aaaa73406c81585331ed54eae4708bbaa3bf0fa4870413582ca042409a518b8a9a1392736c0f905b939863498c978f521b625e3c51b0a69278e48788ad3015238638e8337071a0ddca0e89e30f5239b486d8e690ae2602c5e388e112020f0c28c851b0f7a31ec5258a4f1a3a4eac0cc8cb3231e48c466e85a723152f1e4f18be5283a2e4c3b389af13560cdc1c6837730161ea447c90db1cd648d43dd83c5278a538453e8b9f0cfe0a1cab38bdf2c2a2f1cbca8bac93c72ba419b838d13c6602c47c88ff25a20b841bb941d0e6a325a685c5a11699325e4488571092a1c74685841b192e433cba890d29a1731cc5178a331076342c2b8871d28065c6cbe78cc91a4a0604b924c9788365fec94949e3866e0e34a9c82e10e3a507439a980b11f2398462489e313ce20ec64b96c30baa327a730d80b11f20b8438e8377283a1cd42d186970f021bfc86a8e6107825b0ca9e848523bd54f663594e3158954e6a0e8b93173e26ac4d7883b0d2e4c6c2d18bc70f5a146cc058571237223e420992352f2a2eb4a8dc4810a0612c28b7c5c521a120ee41d85a122dd53c600d8805030d49b628186af24d95216b5692cf273551c622b845b2c1922d645a85cca853041c3e4541d822a065c5a0541b8c265a2299fc3b9267d4ff6bb092e8a7bb11e432e53b38e324fb447c933fa3221eec943864d0ed94bae22c9766a39f1d948e752938e4e506a2fdc7370bf5498e39f941ca2bb1a4c8ae523d8ce656da919c727247923d634493fc917b1e8c45e483b8b4206641d886ff107623d288bc051268d0c1638f8304a1e3184c30b86091a75147e30b851f26bd395634493fd04364baa702d4f126bd337e0b087c8996b1a1c45c4c8b88de143a5e0c6990efd2efe39e9116977b140c2714ba1841a093a563c61b0c2e2f2a55fc8af266d14a6294939a94ef188c2db4a738e5a1684bc448b9883622e23e0c7c10739240e30b935529e24a72476c6b32f8d14a630b852891b311dc46c48b989e254f241dc6650f011df645f85b68c5b19f431195312a3616da1d2c69f0c360e922dbc6a309ea1aea2c9c099291d14a69b1929c874b54e494e434d82b214aa0cbc377079a0ba439a980b11ee20ec1a581410a520d3439f85b30a4615ac2b284650af2020c0be85b30a46065c2cb80d7032207b21a6c59307720e945a5834d0a5216763d188e48a530d341e68377022a1cd4174980b074a164c47b83b507720edc41d834b06920504119852917ca292c5278d1d15aa5a7c34a85230b6a064491282f52f4204ec09445978322463a295c107285114a68ce83a5022a2d321a6c34d0a5214ac3d7857130160e942c989010f7a5e741dc87af1986345427a82c90b4e1732295c529069a04542cb85713016164c47f890107720edc45f87bd1a7e337456a84f50b9a169c295859f0ba632cc1f7868124c514ae1da8be5149e292c2958285044a231c65988b91a61165e2948115074a164c1dc8d1c8a530d3408a83a50ae2602c2c98901076a0edc3de85970a5216dc2ce85a10efe1df434c872d14da29dc53588b914e516de2db82c90b4e173427a8ba12fe62a9a2dbc8ed157d14a608a83a50b2616dc2d08593022a0ddc1e6834d074a602c2db83b5076e165c174873511ee20ec1a48233069605042d985290a461cfca3885650ad61e4c23284490af25c9c30545b7876a0edc45085978f5a16dc2d092730efe1a643968a7c869b0d343d793390b260ee41a6811516d50d361e68377022a1cd417483373016)) (q (ReplayFast.packedGroup 6 0x242e62a81151815221692d93888a275e542898cf290f3242c9aa451da30e50ac121867b0e5a1bf428e88790346514c54588852962300a442c7312fc21e1448f875b0baa2bf4598888504f65be2545c1a32d3652c454548798a3a461ca15872d10f252c460b48798486461ca15867b0e5a21e46018c230ae24d4a43cd4b10a3b461c121872d10f2483428e85712b21147690688790486461c398867b0e5a0f3c3c4891d115a4d4428e8ca50c2e4a7228ec243241a1bf4619851ca6a31cc49a88b4aa41b461ca1b487990f2461c3968b3f0dfa5c94121851d8ae2090c38b8731079e1e2448e88ad0ea60e0c33d929d0c52185c313861313ee24843de91870e5a0c0c2e685cf03f62c8448e8893123e21f496886871172147466748798486461c33d872d0dfa311c62f86870ae25c9462a88791171461e33d939b230e4e2c33d82430b321cc437e890922ea1e14b92920ca717090c39886ff271624248ba8789079654ca9c5d39b0cf5461ea15918715e252c49f35187a7ce090ca158731230e4e2ca588bf8a717090c39891870cf64e2c9b7891112124b448ba92330f0a184c3548b4528022c9a9f3c67b0486166434287310e2e4f9c8c38b068b331cc42cc53e78e624f9ca88c3cf160950aea15867b273624248ba82a2a85750aca1bc72d167d50ae121871727c715c49e753d987a24f9a43cc8792fd54e2ebec9280a4731104271520d8d522c0a2ccc3b925fe24248ba859893ef1cc4bdf944b2a611476bd489f70f864ab43f4841b2a2214fc28e813093ef50044fb4cfb8f5249b2669c6ab16c5236e46d86ab0d66335246dcb590d5e333a370c7310ae21b849c54599879e1e22151c3d1116d090ebf4867b04860a8c97f8909236245d437e859925022a2446d8b5b186716fcbe24a89879e344a46dcb0f165e063c92c83cb27a9166612186fd0b5a16ac67d8b4885475fa412183c505461664b4e8ab515825bb439c94b11511166637f97a714c50a8ebf483b9161d090e669867b2fd21a1439686ff1a020a8c56985991222242443e925b0486336c45c97951962346c3d497a70b3e5bbc63c42438b322444968824319a60a8c56997e90cf61a1439687170df61be446d96150f52140c35786950dae4a0c30982a9186617a246dccd32fd2340433d87170dfa32c467a97251a35166666997e91a0219ec23ac68529c10a8ebf48cd31a0219ec34294e10486334c9068cb11a0219ecbf486850e5a1bec37c8911121220a492d88db082611d468d979519b658548ae827b0162166415182c10f524a0a2ccc3c52fd111d62cc88db0826242492d824319a6483465884750322346a23ac1810d263404bca96cd19b611d4281915d035e12c22ccccd3241a32c437e859891b7334c38b8d012fd22444968867b0d0a17a430989092362496c9068cb104861cb43d4926d19b65e5468d8485244a068c2da818118f24ba446d8c3907965ed2906d7e919a6340433d86850e2e1bf44678cf51222346c43e88b92e4a336a69eca03088e4f8ca1581532491344e3c587890caa50da672c5331ef5334e59e82430d5a2fb46698b4919ca1bf467dd725165d339633d97e919a633945a483b925fe24248d8891110fa090c35686850df622e458f8afb2e3e473a672ccd30dfa339467d8c532e4a319a67dccd30dee33ecaa28cc099f71bdc12186ad2f1133966728cd30cf65fa4342939b122221f445c96e318ce4a646224ce599a6090c35686f719ca5e2462e4cd399a619ecbf486850e2e2d5459e4cf5a736243c449891110fa146c20d93b12c1a171429a4cd3967a5fa433d8b2f2736243c1b085c30e2e1bf428d8cd32f8a1d649ec8afa99a71bdc5979545161d32ee9a792f891b3106c34388d89867104c8ae4c1f8a36106c29e48d989e22362318c4790a361a1c20d875b0baa50248b89353114e2294968887d0cba224c919849f09361a9429e825f08ba039c0b2863097e31d6c17491b52419090e1218b3c8d7f5c7446f424384861afc2d386fd2aaa2fc460f859719a5307e33d8c1f0f061cb43d286bf17e2169c6198c810a1a106c27b914103225e8a619c6fd09165a325f8cc1f0b5a1afe3968b670cf61afc33e94e1183e1afc350890922ea1e1439c878b04860f2c60f86ff0b6a54ccbda83cf17e1090e1218b488d7f19ec3968d3d0d0a090c6898c1f0dfe1bf437b94e1121245d435f8cd30d5249643c283cb0e7230cc90a81550b6a5eaa35fcc1f0e5a34f433d868529c224248ba928116b2090c4768d128487307c33d86fd0dee5fa434286bf19f65bb491c87390e6e334c619824316b11afe60f85ab2fd219ec65d939b0d7e244265dcc1f2fd219ec34286fd0dee4e6c91c8909197645d446b92812d5e33d4121c6b32802111ca15824308e654da35fcc1f2fd219ec45f86bf2d6e13bcbf48c1f0cf64e6c484925b22f211d48c3873716b616fc9f146bf983e5fa4350876b12361e2c458867b0d0a1afc1f485d0a5a719f420d847922e213dc96957f98e725fe2bf4c72d16cd5ade3429239165d4e36350878aa59f146caa351c1a4664b3c3b64c1f96d219ec39687170dee1ebc60f91c1243a334c67d8d3d0b52146c342954696ab146c5aa51c18b86470290ec5c10591307e3d78b61169216ec1644b558b52551a33dcb530cf62cda58dd45f0b765b6233dcb552d6e1cc433d867f29c2) (q (ReplayFast.packedGroup 6 0x304a4f1c8db0d7e04dc6718c0f12cb1ab45f648db85d6236c5824961adb21e8246dc243286e1afc38b85748dff0ee49d9457585d21cd44b0896507720f349fe933f06ee4ecc41e8855069215cc2ba83f507e60954baa46bf8e5a19ec12194370d7e1adc09b86f7164a1bfc35a97968d7f188c34286bf0b6d1df63be891090870ea4aae46ff8b7a2c92175d6e3026f0bac09b8b408c131aacab745298e6614a22e9d23325a223fc2b8929d0dd64d0a176c20b051d04de12185710e2e0bb409b867b0d0a538448788ad0e9e244496896ad042a1d5c1b788930dd65f6c29c443f8f521b72176c72d05d62daa09bc2430cf6188c17582ed087e04dc65686171a6a33fc309940113c6335a176c1370cf610fc34282430c2e0bac38b82ed194e33e420d94e1121e224c45693f129ad0bb617682eb16810c9e1dc8c6085db1bdc35586130c12513409b86ff0cf610fc342824306061c5c20d857129c2243c44988ad29ae210c54541378cf610fc34282430c2e184c175872d16ba04dc19382ed19ce344435594e112261ef43d485d285db19ec12182eb0c2610fc09b832711b6185c67c86ab10861a4c93686d7197a13bc2d482ed0ba1236e193867b0486185c17588db0d562d7a46dc2430c2604dc193843f0cf64e6c48987bd1086174e34986d70ae213bc2e948438e5a1ea2193c2430cf6188c17586171a6a184c67f813716ba345c2b88b8b13e904de5ae867b087e090c30b86230c260bac09b8b5919fe345c23a890924b65e544fa413796ba19ec21f86850486185c30982eb0e5a1c5c09b87a924da210c1938cf916aa3342193c243026e0ddc309872d0f520cdc34981f70df61be437b86ab25b2398436b965d0cf20dac25190fb064e0702421c4cd19cd04de5ae867b087e1a1412186170c260bac39681371a2233e4a70890924b65e5467d8cd0826f1bdc35597590c264b643498b5d0cf610fc34282430c52189c175872d06061c5c3d48e6124da1b5c13485090a16210c5a688db1422284c50a8c6103f607e43e1808f07721fa409e81371efd210e601884329623092601d4b11831210e5aa8842972b42ac2f3903e96bb1bf4b8949f5a802335a21fc72d0f5210fa222cc7b032e30ea21fc24305d61cb468185710cf6188c69f86171a761aac309843f1a3a500466e85a92f2a4d4c92d86ff115e1a4c36b84ef266d10fe175872d0dfa10fcb928cdc887f090c175872d1a061bdc33d89f5289a188c69f86130c2e34ec96c86ab088a10fc5ae86d70d264da46594b5d897a090c175872d1a0615c433d86fb16ba340c36c86950d264ac456a91e5196655f42bc841b1e2a429c14c904c96bb12f45258a4f0202143c8e7820d182d27d630b86231a7e34ec35590f093c719ec342939b122221f445c48db8cf60bac38b868516aa2cca421d4b118191bfe1758b230a3b2c5c33d851d048611d448788ad30165e4c576451d84861cb4647851d188e065cbc98c028a3b0bac8a88b22899b278c9cd42ed90864e6a175c2eb0b5a147417585a70e5a1bf46798d331f5a068c2668c83188e5f141e782ed194913365ca8243099a0bac2d3851d0dfa15c40d0819d034619ec39686ff0df61bdc4fa8c55022a0f3c1768c0b16ba335446d8ccf05f648140aa97b5239e5704b6e8369050a476a7d6d4530b3612146414d338a3a0bac2d3979d099a19ec23a890f115a19ec12184cd0e6234cc94e85292e9534ce33d851d05d6169c37e83cf07724df40c094530b36121458a4cf384861334398867b0e2e1a1c20d8cf326de2444487890925a2224c8ba93552466184c69992190caa3eb4ba383b923761bcca2d4fad8a3a5f1c1754d33899a19ec1218cf326de244496892330c264d5428e86ff07960f3ca99974699e7147437e97250e5a2cc266accd52f8a34ca5aec73116b921e643c92448bef185c2fb4b958dfa5c9428e4a8b883614fc8a281630a9e14ac7d64599923a22b494e42ed85d6169c121867b0c2e1cc438b86fd0dee0bb22c4cc07022a313229dcc69022a308a28ec2eb0b4e1624545867b0d0a090c2cc853b0e2e1bf426685710dee05542b5842d0a3a2e5439883b9079e60049bf4b958dfa05545ca453b8b32090c29d8a8a99a70ee41e7937e96bb5a2ca984a8b85d616ac545451d8e621472545c72d1695162639685890b322d2a4bfd38316051b862d68c4c8b1316242ccc5ab05d5162658394b1048614ee26682eb0e6219ec38b86fd0b5a5d9c2948c071866307228ec61726ce17da266c4cd05d61bf42d697251649133617585ab16690bb64649245085a24742b088ad27010bae12182eb0cf61a14398871727b2090c17582ed0cf6166458294b115e10a7e15280e5053d0bb612182eb0cf61a14398871705da1e24a70890f115a1b82176c67b05d61a1448d87bb29c10bae1218717286e4f8c3968afd16ba090c3988a8b079e504448e88ad123648d4449891f110250dc28e867b0baa1cb418187170dfe1bdc0aa857113ee1d3c3a986130c4e18a41b7838328020da4bf08059048a25fc4be8cd3166218242168445182e2d2c28d96c308f60bac17684c90b12133407081850a75305e24291b3244914ee60b803d008214ea60bd1f70f861fb467987b496bb305c3968b5c99e71054098853a982f090c54583cf2822247445694370e6219ec38b861724d52a2e39694b11621) (ReplayFast.packedGroup 6 0x3ec04754c39c0e179c71e52ab8bc2011c13792ab0455526e14882d2992f17742f08d8e945f28bc64b81552905325e64b8d94a54f5aec65851ed8532356a64bc6130cc219a464b43c7878e4b8a566cad30c2e2b32517c6130cc236543348c9729361ea451785dd2986365430986610cd21b5c08082750ce63a4c1e183b9254e2f641ab91ed1616185c63c553388d2564a953cd950c26198433486d70e061c3c38885dd0df60f0c5ec83892f16023c23784630acd28be6ca86130cc219a43d486d704ea17742f08d25145e3ae42fa82491c6128be5198a2f020209d423192a72546568aa98ca33145e19a433887110cc20ee4aec8c72a98728ec30b8a4899f333e430b8d00a96356fc1d8549b8bba34c469d86171a81520e2ee85e11b1e5222a2dd5a71bc9514e0d881a5264550deaf18deea85b5b5c698542b87763832a13ce190532359a9f8cd3104362b525aec6710cc22d7293fc5e10bbe49fa9f7c3111c2508d611a85e89b2b1eb46ca4d999b3214cc71e53e78cc21bec0da8780a1c7020403c87030e1e1c4438486fb036606a49954d958bba18e46ca90e31dbd4f8e0da84b09c97386c72582991ad14f6670d8e6b062236c29d9c7030e1e1c4438486fb039a071c99553a78bba4e2e04380850c79438e2ee90e2a4ff46cc93f5389ab0637fa871d0e30c46185469c50e38bba438c6974da19b4237bc6f583eb1bd14e1e137822a866b37fc19a8de8a7073a4c9a8ce6b07da38026cad35117be34ac2ee8d350cc22d8430b8d9527031eb447e537f84362b3a9a8d3510f560c0c69585e1002e2b3c11783c125c54d462ee863926a11f0613e82e307e20f9c3e09312a6a334ac2ee93511a694df6171872904fa086c98992fd06294da670a85e71d4d4d9e33886610bbe11a49aac4b708514706342816101c61f1c8fb916d0fa61fb48e080b3001e5a0a6cac7a72f75047e08f8d94a6a32d8430b8edea6231acc2239668a5e711c45454bd997c62f4430b8bd8a5e3199c33786d8a45b04dcbc593ee93eb27d498882f723d60f54916826b0e8e4bc4bde839493eb47ac3a382f707aa4bc4916931102aa05fc4fa819f03364bca9a4c0fd25514a9623792a493eb0f54916817702fe47ac988826b0e8e0bdc9788155076627d4bbd828d25e71d1c12296dd2f6d4ac634694b2a4f740b48ab85c922c949b6816915f0b96455a935d0c524d644da4fac9f5049149ae1f4902ca41b197cb2651eb80fa4c441ea922d04d652c41ca51db858e25d28e9c7310b561c742b888852a914666a13876c85f30be48cc51878cbe587a8b9cf55098e452a8a8d159229e130c7ae51218e7e148c69950f18d6a120427650a7adda2712826c6af00b60154240927a9f5b1ccc8b94f7d8d525c6a78ac6af0cca134436b44e388ca11bc2714e61808e584a481c733120534ce02b805b0ad527be4f889ef006d34469a480cc92c3068c97987070e262582288c3ef07d2442a267c46323d61444267867899f70d0411d4cf380b6526a673d78f0cda54ea671c7ad1781335e8878f7d0a66448266ac3cf29f533462e083d90f3b1cfc3ce4ca7844a14a2652c38d21c1320e34c8287285a1e0262cc0b12edd312e41a8846988f04dc3b2867109225daa60bc1b30665303e3b297710b35302e09b87650a4616cc39f97732f1d300e39b878c8ef316843bc4bbd8a364e1a107c5dd0e86111c3598a030e2a18440aa94db041d2e2e24680d509d92d7606084b89517177431f4a898cfe1db253bc6870e421db2509c8a9124222ac9478a88942309cc11549f585fa0a2c1d948ed84d6518246cc13706660cbc13893ba8b0b11ec2c248b98eca5cca396c3b707391afe35b87ac8cf71bcc37586e507720f3ca4197dd2ce21db2316c137008e011419840d38a0a034a2dbc18f2ec915d609b94ef027651e48d14529a3ca1844bfa860a8a3b1fac3db805d026113362e087af27210bae2ea88d8848712045de41378a3a090c4728136848716dc2ba824305d619ec3968af9099a2d8a28ec62d0aea1afc09b85b30cf60bac1218475122221f429486850dfa27d457b88ed15de22e4aaa851c93eb19ec17584cd04851afe316857505d6090c4fa86bf15e625fe0cb8b068d7f19ec175824308ea242492d890f115a14a42ba83030e2e1bf4bca86bf0b4e25fc5778c3315ed25fe17582430e6a065c4bf8b0a93eb1cb43d7813713c71ab4976462d8b6e15d4175813704861cb457e8b63032e1ab49768b108b6f16dc121867b0d6e15d417581370e5a1ebc164857115fa1cd42de862d166116de39686b705d61ebc2db82430cf6188c33e8575026e1c5c23a85291222243c45f88ad14ee59d4a6193a715e516de35b872d0f5e16da46dc00b043916de33d82eb2736244445f890f0486188c33e813706061c5c37b85290b6e530cb4786be90e301449574575826e0f6c09b872d0dee15d235fc5710a36224c29a84190a7222b49a98685273655343b5890902c222c446f925b266e160c2c080eb0212194c09887ed10e213fc31186bd07e21d5a175c1370e5a1bdcada82ea8aeb1704bc042eba86e19ec12188db2736243c45682eb026e1c5c37e86f70aea2fa4b3a861718b230ccb3385c118960f2c2d496fc8aeb50dc12186bf0e2e15d457848db91b61afc09b872d1422278c35689f49423236c09b89e328be2bc24fac7af23a6)))) (q (q (ReplayFast.packedGroup 6 0x50e405e42d1959219cc330827104ea38647238e8f056e0a5c53340bd95923aac76687a71a0202f42128ac9130a19cc3308e8f2bde0b440bb8daf0a66340c735832685a30e2c33086732bde19a404782d12c8e54dc15b40bd9a022b242128d3502ee0e2c74780450bc208ac05e808f1292293a05ec04500e639ac09d956f017a564269acac91d9a3aac6d785331681340621287110bc21bec00b822b28c127566308c19283a34023d3c5e113aa09c41158017159234d43d38ede9a6b17844ea82710456005c02385dd1a6a1eac9c48e93077254c430a8a3b1cd62c2a9c4c5dd285934d62ee8d351a56185c5b049d58f5a27529bfd5951b25390676f8ead0bce386a514d45b1bfd27565648edf1d5a386c2f38b56929319cc33083c5077225244ea959714520af24a4c6730e2219841d881ab129136666cc8e40a44734ac9bf8bde9cd719cc38894b09b2b07841d84c9f884a19cc38885e10bbe260c57f8985079a2c4c91183b2959317742128279287218fa2e9cc05192232c40cb8c48887f23d4bd894fa884b10fc33086fb0ef62b242128c9f0ba62ae6239889b01122a2a2e9c5df084a2b2464f8d950d9e577421f80170bc2284433987112712168ca2a81b3035a50dc1d894271cd62ae40db85d295732ae41db8c609cd72a8c1db8c488ba71c9c20d85d31cd638f414b8ad2a8ab1c4437d833328aa56bc24c8bd117c62eec2e98b9ea71310fc33086fb0f01327e33486611b2a1b6c64f8ecd16d215c45a04c9f88de15e40bf817d27112b26212843f002e365437d8dbb193e1b44ab48ad315922ae438d85d327322a8aab4ce192b4655a4697821b17c555a6ab48cf117a215c41bf8ecd2f0e399aab4c21b2ad1568e70c87110cc21bec2528e8f06660a740db8d66aad31c6c37d8bbb0ba64e645cf54c388e636da9b1c7270ba5327e3308c9f087d49a633486610db21b7493492a784f24bca6dbc2771515109621f8db71b2a198437d8425254e1b543c093e7002e36ec33987110bba1bec0d781b707620ccc5ec84992f0e50dca1383c115994a9e3308c9f8df61dea212c43f1b6e365433086fb084a1b543bd4425887e177c21284290ce2198492a44258ce219842ee84b5084a4a9c64f4425887e005c6db842526c60b4aa13cac9076e31ca9b1c43f002e36dc6dd8275290656a438885dd0df60cb45ec91f92bc936ee2f093869b6f10fc5ab8db723da177421f8017159a19842f084a51b7547b62ee8017159a177c2d192a719f210a420d8e3d1ab60a6c73b4db78cc210fc37d86690c26365436d8b571b6e1e026ddcbd9045e086c70a4db78bba177c25592a7036a33e4214841b146338f4517cdf307de39da310c017159218847038d4d05363832310c017159218846a882971aad188614c829d1c6d109621f80171b2a0cdc33486610bba17842ef8087010a0364115863f145e4d8c36d80fb0a1603fc21295df23da28c46928ac91a5e560c30f862103f247dc3fc814702aa35246dd82991b6d47b62ef8087084a178400b808504561774566945b29860fbc70685e723d94d8e04385dd010a178421f8017045619c433080f902022d5c56695932ad24a9c73585e71ab60a7473b4e6b9c22353424b8e0e945f021c2ee80850c7e10fc00b8d95284e39ac56493630cd219845175427810e1774042863f087e005c6ca86690cc22b4ca138a2f8db628bc7235427810e1774042863f26c539ae04385dd010a18fc735936381fa04046ff80870bba021431f96072b9139ae38d80870bba021431f843f002e365433486610db6391c2858a2f1546174c55c4ad59bd20a5c6f74a2f8bc2021407d822b284d10fe3d4843f145e3b7a21fcad51cd636542ee85e104f256bc31f92f308e610fca2192c90e221bec8e1958c887f09e4979843ea47b0ed463d4ec587860ee45c9443f8cd2198421f4a29808619cc3888a290762565c05f813b244d381633486710e2219845c989af2bb229f256ace6b0ce619842ee85e1247a4d8c1c38ad5064608ac15d8e052cb63b12702cb6b0bc239ac91e9363070e2b54115821506de28bc2ee8e8f077254c45858e0518f13b162ee863f25e64b242398ec495ab39ac91e9363070e28bc33886610bba4fc4ac8863f25e611b425a95a315aa31ec65983b72b4f355c73b84971cfd568e3388661096a1774acb8e0d1aae39dc73f849715460a6471b92c91d25565e1dc83c5153556466b38e191d1e0a7456a83b915353b163388661096a3b146b48ead1b6256429f8c6730cc20af26d8d5971b614d8e7358a2f0ce61984abb95af057a4fc4a1d8e8ea47b39ac1b785dd247a2d5c3448b6b16be2da41e29362a47b19cc330923d008e0af44a24e059c0a5ab29b1d4b326c64d7aac8c4971921560e6a58de905323792ab7c5e10bbe01ecbbe4949857a25244a295beaa9b0aec1154e6baa9a39ac3d492689cd755345178d951cd637fc3688e009cd755bc1f68e670da239aaaaec473151555362ee85e12a9a363caae556f9d1e1b4474953f195aa4fc45f2555daa9a520c381871106cb07341b2555595aa0edc63d554d8f52365438187112aaa55340e68368aaab1c0c38883652a9b19a433085dd0dba1b64238826d0c7d55267218e150532358aaa2ce331c120a646a9542b84ba098470353f198f64fc4a154e5b9c3e17d472d5537808e19cc33082bb044e) (q (ReplayFast.packedGroup 6 0x206671888191ced210675185e101da038407380eb1c7a35fc6ad8df3288638c473b8e0f10330a44afa463d84d648ea1e3c7f5078e18f416843c7878e370c3fa88e8878f0f1c47d8e3c8f4f036cadb43c7878e3a5c40c80e90f4d20667128255078e3a5c7128051007a177440c87c30896210240cc1610f4f07346f943c787960f1c38186690cc223ec71e87a71d4620644a287a117ea02f436d83d115f125161f481cf1be520662ee86b70d7218e475547a79d5a389447d8e3d04aa19a41e583c700a200f438185dd237e3aac3d388190f4225143e180e901be37cc0e58d7e928b05840b28df31d4a585c1c687a904e2305a40cc8190fba156c0f28ea11afe534406f8011019523ee756827502e20f1c7128051007a177447d8dd11d560e2cb0b82591d4a05943e180d9128a3a8c36a82da928b1c442f086fb01d6039c6f98d5b2886470a1e3ce2510321c0c33485e1066e0f1c1ab89450f423ab45fa8eab04b208dc1018e0f04e208ac00b87a897eb1c0c38785dd2bf6267623384730ac125164a281650a963a924a2c3571d2e0cdc40c803d0bc226744a28eab0f4e0e1411b82031c1e011cabb827104564e5c73b8e051afe037c06d8bf49c0b015c2ee811f1bb20e6458585f50ab63a824a2c94502e2015c19b80511032381431b8e0e9c0b09e42f08047011e4bcc2258ea30f86039c0768bf59ab6510c71e499d84aa096471e8bf51d5525160b880570bba021c4a2825304aa09647078e3d1d564aac9ad494581b2021c02885dd0f8621063d395fb1d550f1e19b87f5078d18f61ad8337078f276c6e1438580a209643e140cf870a033c0b3815d1be6370c1b2c057022e072c4a240cf86ca0f1c067825700a2178431e8dbb28860a446ad803b0f861ee43e88817046e0044059463d80a2383caef820326ad0f1e0678385008a095c02886710ce617841a0833b1b863a5c02b8117244e4b8c0f181d9015e37cc6bf8dd92886059c1e38dfd2bbe4f22067c2570bba112c7568dd11b860d0431e8dd11b8601b4034844b1d56267422981010daa3a8428a84bd09b235fc0678f250fbd0f1e06e8e04870b21046f9836f0c420e141a08dc31b46383c188820302c6574412b805106ca3ab46e887b9255e205c1488239078e3aac2fa8ea10a9e156c75285c71d5137462ee844b0f4e18f475547a78f4e114c2a78ea090830dbc31092e30709188638886fb065e57a21c2cda302c6574412b823300a2383c1018311046e206440b880f108218841c2836517ea1ee43138eaa9b6f041c9974bf58bba4b24756480d889636dc4ce436584ae46ec70782031ba20d946f9881717ea488411b4365901a0d944208eb91ced4b8e1a092218676370c0e68e969d7337446f991bb1c1e019412b830d07be0e1474b8341039a370a1b2d1bb1c1e08cc1bf83770c423ae4a238dc3058a38f41b28df307ce037474b8e0583c635fa1b2c36f0e061c440e58d7f01c23a8c1b28e04a37746ec71e91ed87d639da8ddc5e1288639dc6ad83ed07be036c6f98e9703a235fa75cc36f04660504a44837706fe383c310944705220b1471e8dd11be6381475180e71ab638c40708d7e9c6319c433093e3259538162ee96611d56185c3118ead0daa30b26e8c3ed1ced18f613b86d10c7937060b081309b2f0b445278e5907e238f264fc29d288d2fd612b8341046d2e4e0c6922693830f4457549ab9b2e37447294945808a514a316c26d25e5109630b861516c102f605e83cb193d02f605e8e93017a109431689c11386198437d877b172630ea1e3c6d1135502f65fa84250c5a270c61580bd0e22178437d83c71876005c5468a11065a2e044a292e2878f184c21285dd186230ac3909485042a0f1c16086d1186a1a7c9104bf5884a17743168c3118562fd430b8c3897eb10943168bf51876005c05e8e67084a18b44e187110df63a3c4a283eb1c0a0cb25fac4250c5a27044e18e8f17270ee47358bf4878f109461580bd0ce61c4433086fb056e0cb454683c71701293e2ee85e104d2092a08cc0450bc2177c0528119006d292e13e91ba935f4eac5f149aba74e5b4a316c9af1ce218b421283dc8c5b26bc05e8e53149618b41b889ab1cd518b638886730762394c525862d2b7d292e02b80591b8126be05e8e311496009403a9301135e04fc24c4a4b9c6225165258017128a26ac53e83b71cd62e4a4a2c3c1076a25147358a9a9497293c5258be5076a39ac63d4a4f8786293a718c9850e2219cc71883b11d720ee45894eb9817a1c4437d832f065a19845b580170f0236ec0d98da09c631bec05e8711065e198471881ad0f022daa718c0bd0e2218b41dc95bf162537066e083411c4538166dd8e46888b11146814d35811602341c54c178e22198437d8c17094933c66788eae95932b246fa40bd817a109490b95929a03340422f845d1d753406a318ecc99f3177cac54cf19d8217d47144ac99bce17d46ff4949892a10a22fec5fd1dbd1e9e22c845f1d49188670782211c490b462ee85e12af102f605e87a715921094334866105a218844a44a4f93560f141dc8e048c43109438885e10df60e343d4801728f602f43d48425071a198437d878102ee0c8c0db96e523da18824a4c6d92dca05dc6d885dd19f233c2168c17f084a0b422fece310bea3ae205ec425017a0c9e0bf82d18bfa0e4a05ec42505a2) (ReplayFast.packedGroup 6 0xa746f740a59bfe37dc22e8d931bb6352c0738335014a058c0b28deb2ad637e2052cc4f1bca325c6f380511bfe097c01f80490bbe1f0c3e880a51b9e2524b1440a5992e379c02a85e10bbe029408f80371b6a041488b834303ba37c219acdf71bb6352c0738d931bfe11746278de504be00fc02a80490cd219cc33083350db6560c15c893b199e047c6da81590bbe25248b64ccf9276352c6c98dcf2bd61f4c3e38165199d376e02a85df0bc2012404e80370e1e1c440a88da3955204a2667d67d1bf1331e6f58dff0e9a331a627cdff189e37ac13295331bee11742f085df2cfa37e40b5874d198e510c6dd8d4b052210a4a2680e7092a37d4029916c998f19a433083350db62d82627cdff2a6637dc2f085df04e255dcae5822b0606364cb3e8df902ca313cae9803d052211746a580e729560e1491d8de6989f19c49c78e0497ab09e48f34b938bc2177c02a809d006e2ca63878711039607140944aab80aa1c3c3888aa9039604a24f6c5dd17aa269a420c7030e1e074c3d9c1cb0ad5030606787b313da033cac984690bba12f48fa88411b46177c03c84290192033c59480490e061c3c38887090df62aa40e7932b0252030491349ed8bba12f48fa8df5098639623d9c0cf13da1ecca268df48f67033ca9987b29553062c5c947b3819e177caee8e0f019219a433886730e221774a2684e71d6e37cc7028495034e03149f38ddb1cf60ec455487b3199e2c2c1df8aaa9553331c55483bf189d1ece22e80e10c2a1ecc27f4df39be63812712c7d50165383ea268eae93db033c7188e592a6627b4594c1b10366383a4f6d4bd2a663b042298671085a19a406484e70bba369c4f68e2502f62ca407e8ea119e22caa750c04923a2293c235833706b63aec6e394b50fea1f4474b4b299d8219a433085dd0db62ca459586151659389674c8671085a19a406484e71cba38941f28e3e9c4b39746d38ec10e22177437d86211c220cc41888ba51746185c5d449ed9b4e19c433480c909ce17742f08ea11b1e33c42ee89ed009238949d94ea1807a3b0402680c91c7e56c4131967d1d7605943e387d31d2f177c2148ebd092a12bc00f8d5e9cef0564a1447e3903e1f8a71ec5dd1c793966a998df69c7b1b4c90742d186b60b42718c0cf089e38c46fd94bd09de03842ef9593085212542578d4b012602d43ec887509fe1adca2083349c63033c338842d0cd2032427784e70bbe38942148df38192383cb3e959321c612540e7948b1be5389633886730e22178437d81a7036a4f9c0d883b11d0e36ac702938f28fa17841178e1506262e145d583bf14d9383e33886610bbe4d52702c5df085137ce6b08d5f0b8a35926e0c7030e1e17748fa856a9b473afc2618eb4846b1c843428234908313142638eae878f524c05940cf819e368c02288411b8237641e381171d4e06b40db81e526453766381870f1ba3015c02d85669b87043c0a24a8b80ee01e45454dc19082152c1e34d978b7a1ea21e3cdc31d4e033c6d181ad036637641e38df29ab701549ef43c782b6043c0678da3036e39dc6ad8095078e57b43e987cf0fee20443ff8143030e0cdc1da83ed1b2e396471295cb288e383a6bfc6d523912fd608b922694631c0c38781e50acd23ee367863890833a9c47d80cf1b4628bc75480cf1b463a942e388408233015408c4a2f82f214c247dcea31d52033c6d185c9108306cc6f943c785220a7414d8e0f1b7638f2067c3c71cb217742f08841019e363c71248419c7a0f1c8f68e588c7b025407280b2878f0f1c31e8a309033024c059463d9b8220621e3c819078e1fa42f0863d1ab6010c04f94431c1e39dc18981a71be605840988105020e489c02b8dc28c7b18f41e387d1145e21046bf809311f602ca420ca2f108220641e387e900aa2fd40528dd11be60584a5581310522041496e92269ba31c4437d817b238a49f2517c81901c6036c6f981c51afd23ee1488a2e903338146e88df3078e1f446ec88191ab623ec71e81090fd238c40984e05878e1f446ec88191ab623ec7028e3c9c630194af58291269123ee07288fb2bd538166e88df3060605ec93e4dd19bb220646ad863d078e1f44af6829111f638f4517c27502020b7436a8eac9033376451788191c7a374473b8109078e1fa40988303062655dc7074dd182f618f407d8043078e203c0b281591d4a370c23791d1256a38941388e0f1cee0a5cafa48198c7a010c08483c70fd209d440c813102ca05647528dc308de4ad240cc5e128862062517cdd902120f1c3f48df302c204c4420c3032aee206670783131ced18f640c8e3d145e206471e83c7101e18f471288410fa237446ad81b51d4d374647d95eb1bb237060d48ea691f71784148829928f2383a40cc3c7101e18f471288410fa220646bf8dc11ab6024c05982911b7623ec7074dc18bc2510c707863d1c4a0f1c40787e91cee0c4cafa82911b82027c6ec8109026205849a48df29b8319c433096fb096206bc0da8dd91be625160848dc090330f1c407863d1c4a21043f4805517ea383c40c8df302c22514021809d244e041473b83130261251631e8e25078e203c4208bf5128a383a60bc0f325512fd602a8275078e1f442f080472aee08aca2183030522356ca5595eb02b2376408f8dc290330f1c407863d1c4a383c40c89459ab623ee73b829d2be9))) (q (ReplayFast.packedGroup 6 0x36ac74389a71c2914ae0da823b1b0d0ece0a388410a5606d46c38147108214ac0da80e107663af2295c1fb1ae203842954841828e010c387871100aa368c11d452b876637da11dc0430bc2177c6ad4147828e08ec1d9c7030e1e0ecc2b3423b828e08ec06d80e703f637dc6c187030e1e074c2b241478476039406d80e703f61c0c388852b1bee360c71f817d192e051c13a81d106da0e4a0a3c23b01ce14ac42080e51c7e325c7148dc71cba0d0407381fb1bee036c6c180650e0607440e281471d3258946ee87f5017a043c04a8801079e061a420c52b0476039c0728e3f01b6360c64b81fb1bee0364381871110820234239846519e221740e8836d2c2d217611d80e701ca38fc64b8e291b8e029420986710cc212d42ee8e5d29060d046138bfd08363042420cc971c5201540be8dc7014a17742ef844910824a8c0478e5d290609bc13b83411c223b0467885e7184d210600e80d68a5708ec07280db10ba14ac6bb89ed0e061c3c0e9856a8a5708ec06d80d910ba21044f689351b1611bc02d85dd0bbe11242a38d891ade14aca418d79149e35d41a089b50e061c3c38887090df62aa499581b31b0d26d60528047198e26d2295c17d00ca0364052866904ea4a8c8f380471ada5ebc6b9852b0bce0c0c50c838b0b562fb405e4841936e210464b8935165226e2420c9b7126a520c52788411373362c6c085f51ae926de49a846f192e333c4209483014a17746b78d8b1aea35e41a089b9184e26dc2f392b904de35ca667c27505b61b545948d8c998f179c6b94b2984ea2f6c9dd485d88de08ec07280db03f603646b88de910ba136c28a86d51c0121764f687030e1e15aa11dc85d1aba07ec6a5823b0a8e074c6a280e11abe0ece23195a0847721746ae805b1a9207ec6a580d9014a1c0c33486710e1e17742f085df0aca08ec2328d47089223a43fd88150766351427480df1aa224d46b38b292766363c03f80471a9e3534a4d96529653029420986710cc207d46b486d5035212e4ac043b380b607ec6a587030cd219cc38885e10bbe07440e28b2901aa35641d987a1006e4bd405e485d8e061c3c216885d0b4e15aa42ec1fb1a96359442e81d31a89217611d8d4901be35446a380651aae14ac18183132bd2353211dc1fb1a9606cc6b14069a91a23a2033c20300d2019c40f881510ba08ec11083730c5d2aae02c8a4f2546520a4f6c4d91275269e189852a927717742ef94cc926b11c471e481d903a050a47dc1b702510b46128826304be0b423f7c5dd11f510a62f0825104b608b470a411f889e47da067c45323ed0296067967d019e52f42ee85e1023e09440528ecd04b2092471543358bc23874a2192e0814b047c6e08259019e269c67c80a5066a172c7144335823e094491d42d18ce619842f0954d1c0d047e067944d066a0dbc6d48aab023e358405280cf134e33e475d80eb1a020b444f684952b2610a46ef89352c5110a606789a719f2340408f8da91ac20cd41b78aab05a227b424a80a51d7603ac2f0808d035a36cc3e187d101760a441158e13053a578a08fc0a503f6029419a80cf134e33e46808cc705a237040b485df0fde00f43e187d10852033c4d38cf9198e02942e5816900921c0c3878495095e357c49d801f1b06015408f47ef814a172c19a80cf134e33e46808cc705a205a41b785df2ba610a43f78aab1abe125426bc4d70f852aae01e803f0076333c6a342d195560b446e24dc1814a033c4d38cf92b9136a606789a70bbe574a6d3c1090f910cd606789a7066a029467c85df085212bc6d447ef9b4e06b46ee4335814a0cd406789a719f23404ae487ef2b86370472f8dc9289a3ac26e4c265014a038c01d80cf00a6531c3e9803b0f861fa42f085df2b2610a40468495016a45b40078291026208ac9f74dc1814a033c4d38cf92b92038c01d8703066a012438785cb1cba099449d8cc71d5e531c3e98e972b26360c03c811f823e159a663d44d019d24ee05280cf134e33e40718d271c1e025401d85df298e1f4c49d47ef814a038c01d8335019e269c67c85df0852513424a81ad1a4e025405a87d30fde531c75885cb1d5d1fbe66382650fdd333e6a695cb1aa5331e132825f1cba572c7084bf580ae2fd24d3c0cf2a66269a627c16902b63722555c05300a2389a4f6ce05019d269eacd80a4866b05a4060c1671cbd02be128923b25c1029606780a5015e0304ac9833503624d9a4a4c6d50f5d0cd6024959317264d9a060c0a5019e02bc0d481b50366030208cc5dd134e27b4212862317a5030602a80490ce617842ef8aab006e072c0e993071b8102be05280c1019e012433886731b0e06a40da9593015e01e48718151244d029606080cf0bbe35c4aee95331bfe313c6f2825f007e015402485dd0bc237dc22e80a52cfa37e419a8de9198e03b408c88112cae36d408b9227013a560c4a4826b2be525266f39447060647e208cc1191b9e1f4c6fd85df2ba610a46a58495012a50d219acdf70bbe0cd40738d4b2ba637ea19acc4f1bca325c6f380a52cfa37e408c8dff1bee117412f803f00aa01242f085df066a352c04e8037020a045c6da815f222e0cdc1a08deb02ee5b9219acde700a2373c6ff8df708ba379412f803f0bbe025419a87c30fa224ee15a8428866b373c04a8de72cfa37e40af8db51c0a12548fc83032952) (q (ReplayFast.packedGroup 6 0x246271fc01d24e938f600e9248890f00742434e31803a489a324c01d0c9138ae00e91d0806f007401b408f803a023a714cf1105324122713c7632f350bf600e870d05fe0bf414393e89c1f063c1ec97d49c0b1ac41244df58412510a6f9c01d08de4a420a1c15d0285147601e851c99eb1c9c67a4d798e4e35e208fc053023d2ef63ae8bbc90e30bc491647c1876e1f022bac03f10e100c601885749bcf16ac90d4ddf8e6a5fba6edc723259d32ee3918cba96ab1c8c5aa4d758e4235d26b9c6891ae537261dd937c81a712040694c1f8e4e307a6acc3bb1ab1371e34396e895571c6c555403982b200e26e2c109120d0d6622683589b8304dc8d14da9878a4ac231bc2530c6d356e3d18d5a9b4b03746fe496187b225826d1c5252f99363609b93b69b1704dc9d14d89826e53ba6c0c1372a010cb609b832c866704dc199432f826e0cba6bfc5b322411be637c86fb0dfa1bdcafc4d798f4654521d2c733074935d63ac93ca9ae70ed4a8c4d6f8e3a535a088c75d022135b609b91c29abb0b8cc024d598e5256aa55dc71f157522ce38f88b29a9f4054b9c4b298e625172555c7312d31289e02095fc9337266c05249b7826e5482410c2591041269600e847304ee4ae201cc1070261004e24b96430fa602d400380130071047e075811e9343125c29f499982b2041c4a58da49327402c1f390da93071eec8c882e329d219341ce497d8e865d624bbc07500b6015c03c86f70dfa5f224bac16902ce1d4a4b7d1712a1a48ca420c20310810cc609b833092d7519c4b1c5a90311257609b91f892ab0a6c31e494f803a588226bc03b09ad252e3f0886f019a004c218493f8bce14cc5d8493b87fe1134210493184d605dc18f838a925b09c41919551298124960bc92068efb1d1c0aa85668c970d8c9fb83668c871c6439292408bd311bc6bf453f81c658a221fc729077609f44db8e5507ca10fa1b9c2e106e6358229bc53720320f94800453787e2477a20ec45708390c3601f9420810314fc372853680ff212c94788a9122a161c03ec64b0ee101ee34c804982420aec105822c808f007402b92cc808b1c8c9a796cc8073010424b845526d9008632f866f057900764b5897700921c8400e894f00fe0084123803912aa011499f88f92ce9007649d801c8073353c00ec01d007225d44b5862312ed007601c8047129600744be897512ba19fc3be94ba808f258c4c1897712961c7c023801d004201fc1bf897d2976243c456974912de0d84123894f28365c62023c03912e9010e1888fd28073252c4b1898300fe01f41ca804912ee0f0c392807f01020dfc4b5868525fe2444487891525a220d445687bf008e184c31f875111ea5ab42f487570dda086422b83170a6601ec367803907ea0f2cb33403980720c3402185cb1e150c3607191c1000e002405994192d0501ee97f89150f7e010c01c8f0d27224a541e583f5299247047d280530ab6439a023c37f12d60f0c97f890f115a4d7c023896e809300744be40478e7a1ab4010807f25b22fb4123404592c6260c30986172e3225ba00ec01d00fe2ca403e83950c86011402392fb061a356200ec07b00fe007416d86911aba22f496e86430ef61bdc49381e900fa02042bc8b29072a0a440228043007201244cc89a5124a264c2b88aab228a3e2478e8f5707020e0c20c80db2bad0076496801d23b6190c021804711e34264783829d207d007602180470242190c6ae876100f60074010807f01021a4435686dd1ab622f43bf92f30c7e4e44478867907b20a3a496c043008e0484321807d00fe2ca449f839512620dfc6ac90da8c87357403d8043008e01fc3d182db024224b46ae87a31652011c03d807f05b6476c3218a27247e2692321c07f1aba02043d1864300f60b6c59491db1ada01f41ca96f5134135b60218047207a3c1414e90969acf0f6c9314d618e524fca6aec963130532d665a92032f29356e34886ad0db10c360228047061a0c3c7b64d59808a011c82183131ef1258e5948d5912fa252c6ad89750d22258c6ae83c112593576af78287076a25524b1c963129601f403f808112ee0e542bc837f0ae2434a6adc6b7129625ac03d804700fe0b6c6ad892d04360f0416390369ab701ec03f86b705b65c1a6acc9631ab2253c8f5897712762554297894a9ab31ce4391976712ed353e09b92ee91af235c8fd920a9a93146c4774d47a2ee1e2a35ec6a10d7935162d58a132fd934060278e7697e31ce45f849a19332188c4d04cf9809e4d1a678cc2723f64f12667d7eb232e3df2663c6eb11ad309e2d68f7c9823175495e4bfd892e007a594c93b2d492aae03e8045009202047bc90e50a6615e487b4a4b8d1a292a50cc09301b60f1cadb49ed84fa4c4a4dcc727268526de47a83bb25cd26d62b8953e934f1d1c09b82ef1171213642694fa927704dc177978a90bb016402b87130e0a0db2420d4dd2932527a295c6132e8913562d382c884431a1ca85414783f6051c1108db5036a372a1d9ce4301be361a11dc4d5127508860a381fb044206c40db8dfa8443051c0fd8221034e06bc6fd42218766051c02181fb00ca036405284130e1e1c442f08129047614ac6c98d71020e038406f8df71bd211bca218935155637945148de71bde0c4c0989499044114ae38787110252051c03285e1036a14ac06f8e432886) (ReplayFast.packedGroup 6 0x4c7c1f783eb200102ae3b186b101563ad288ec3ef22393b7602c8edc9597188c30a8acaa6af0a6405d5231853248c2772c0df01ca3b8276eceab006e08241994ed7858e24ba093d609024d380e7848a191e8d033e02980ce9a67037c0728ee4953b0fac802499d81f6145a386c6932a3519d63b087630cea1ea470146758cea4d5a2c4c5ab0b5a16246604675a87e3b5c0d98ed726ce3b7438587011a6619ac3318155036a07fc33a808f0e1a1b5c9dd944126d91c363858701133919d638686750cc64df4197936d153a51aa9bec70d04e2002c199946aa6cf50fc76b93570e021c2c2b5856508ca34cc38686750cc606cc0da936705764db4a35833304e2438a9b6c6750cc60aec386832f28d54d9ea1f8ed7036a06cc9ab87010e1615ac2b284651a661c3433a866311c63954137832f057a51aa9abc7630ec21ea474a51c9861e0d3276ec70b0e0205bc0be85649d8f47245a643d3960e0f4c5794e039d8e380c2e48edca6ab1e543d4534f8cc219c425a5347898652443f28358a6870a6c50c53419ffe3fbc1f59008a66304dc1908714a65f0ab4b7d4f2d80a20134796532ba0ca0954843436b86d6031a994c61d12754c9e1329762a6475a14a0a8436a63b4f4c01b4eb985ee3ae2988c51b23a5344e28d8d12a60f2d8427b84f519014bf62d593eb0f090de61bc834b02be1d4a97ac44f09822662977cf45098642ba7c1d151098a13047a94e299e4e130c7c1401388aa004a478c8f1266238a2973c6b50b7a48e2971c64f27c14b862348516a5bb05ec07f894ea2ef01548bb52cf8ce219a427352cd898652443f28432a58b00f4aeb4001809e532c06680010f714af602d846717a94ae607d84692c5d4ad607a805502fe253a958c8610fb117fe10485ff00b211b48f282af090e5802957c1072b49465ebf39197184d4aae2e58fcaa54b172c7c252a381e6023a94ad00121ee172c877436380ae01641b15291915e173a946c6a305d50836921820d2e7909b602c826d011d49fe8898bef223d49d6b1897990855468639391a12de14926393872b17a14906946915891833584460918ca4770a74918c5e714bd48b62e485c722a9489e189893e9dfb010401f803b1df918ce2f384590c654886179822aa43704dc939521985c60ed41ce4c47891e311a21fc2e3087d066e17f819b07592a162b88a84a35f46bc99b500f8d0213dc361487f8a3611e420d92932812403c46185c510fe126a807c41b26824a4a676cfd906823e42608c08b27712f361718c108a3b513c5e6872b19d9003604a8186801709d4138812080131a4435687a30dad001e006800b0012001c28e900ea41f300c19682f3048d480e06d95eaa3eb00ec07291f6a3db039cb1447858e6216ac3c24ccf8b5a333a8f5c3b129aa1c4417f8f6c93070ef44c151df8b424ea24bac0eb0ea61d3c4ba93a09b931a8c27a8dc88c9f194c32797b2a3b7043c0c44f25858e2c72689c6310b564e12666c6310b565bca65bc5ab0c621e243c588a92819300e177832c93eb00f40b080e90f71207612a8f250fbe032c0078011103922de137832c8f1b1ce431888a90b561d6c28d85810ca6195c3c688eb12351e1e23184d92c3518c631885ab124250444898c028c6318c42d589212822212c3c19273026e1e1c45b8cb7161e27d457d4cb79a260ed4572439f8de60e7a318c6310b562484a088b3c98071e243c586e30c8a48245b346318b562484a08891318062d9c28d89210b561e24371878b0ca6160445288932e9a4e34a0885a30c611e1e2d594110f0d300eb44864529c125e66378b8f11ea2a5a318c65512f22c7c3188b528f0f2d6c3528c028ac309f435082c70f0e5b1a184c5d506260c24b7585ec89c358c427097510ac12d7e2d38b5f196e1ac45ff4cb78b4e2d7c2d483610af62ffcb0886ad199a228465b43c7ac32024c1e340a18142031a8e8c289017e06349834d3d84ee09a496c4a0388e2145a359c74523a1054ea00931104da091422387450d665d6469e85611406054c0b98e3d22ee13b25afc5ab0b4e2d7c3a291c923a31accbac9311088e05541228b8b1d2e15aa8e4c5a90b562cca301c603237937262e697150d751f06394821b0f8237246ae83e92f0620c28e2c75d27b9416639291c4a06b416482785f520692436138838a8dcf0ee41e79219123646443dd876f0dce24328dfc03f007a46fa477c3d111dd471601f803d077a5ee2040c041007a15c404051c38a365d328e0c31925fa0a928dfc893106a5d343798318a37700ec020868b282546ce1e183b9170546ae0878186a3470d0420b463d81ca0954962863c955357d418988130fda00e200ec01d15512fd600e8bf4a2ef00749525121803a4eca735c01d1cd5445e00e927e972700745c94c0b803a302a623c01d188d438e00e967299e7007467942f9803a0be2821c01d275d210e00e88429a7b007469e5015803a59aa41dc01d10753db600e93e89e170074ab04f05803a48c2766c01d2abd3afe00e97109d730074bbc42f5803a0bd275ac01d2cf53abe00e92b49d5b0074aff4eab803a58da754c01d25453a9e00e91b2815b00740564ea5803a55ea63ec01d18f93a8e00e94ec9d4300748d54e99803a4f9274bc01d264d39ee00e93289cef007498e4e5d803a4caa72cc01d2645395600e92b891c700744714919803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c9c3555f88d258021d3c09501323ba2094d4d5074e0a340948036aaa33efc2e38fd0aa03199433686da8eff1a443bf54cb8a065622a32c2ef065d42161f783ed2109280e08086d314054f4e64c9646a787199c33786daa49740bc2e29026a3b7540480193d31fe91446288909907c6428a8e5c10923962512798d1db2a9e519a779c76509164f0c9254143867a050a256c2f5065d000e79880db1de50006a6580010f721f7c001946480f712b403d50bba18642ec2e38fecaa9b1214245850ca9ff04dca7f553f88d2118c20844b78d1a12daa9bc0c3020554ce13595daa80b1c64a0254eb8e6253ac3a855318e361d428e9c51b06fe474a378c2e3076a1bc25e6c75f1799333e2b88cceaa431eb43bf4a898e462a22a8dcab7076e317aa8cc1912ed154562858509011d18ce12f8632aa1b0a1401b550ba05a457c2e39164aa0b0f8c89b5501aa020f841ef8fdeaa033fdc1f58fe2a4cf1d9493354ef81f60282a76c0f51915532636294c8a4971a5492554e98cca19b436e536d8b824db43d05421984a5074635518b987e04545fc508386220a645354ffda31650826a7cd4f21063ff25cbcb97193953760528413018a4f22971c5ab25c545ee39883cf05c65fdc8bd54d7a9f6464ca0852e38a364b8aa66c17f24f95326365867886d703ec1b54fb99f5e3ee42fa8f9aa7134e247f654bd88e611bc36d54bb8d5e13b229dcd190a763472a5ac47308de1b7a75bc0a508b2113475b54b186ee0dfc5b84445888a3502a4ed28f293952ae02a805b09c909161228036a95305541ee51fba3f632daa4ad1392032524e2e49130a91b064460548ef8e7223baa45c3d1248a2d129b2c75b0e6e4d94940407d8cf60f3c2d58cb71426246c2c087bb00f952263499504a53f146c94f9794a46f48dc3b7890924b645d4479547d910a22ba66ac3cf19aa464c65b547b8b9e1ef4318546b87a21e3225bc68514bd0bae35482ea8907120c25b5463803e524c3d3448389065cb2914d18f0b493d6633f92289e3f3d64a458f1ea8bb113c03452cd889e4b329c8c5c12721516e912918f0922035aa2ac0f52b01514e1ff844d0869513e3ed87a6a87f21ac21a4d218b523482a0dc10f2b494b9e0b9853085fb1c4417e401381ce004a890c1d12241093e9de824e8d4f1d74353400781c6001a8dfc72b237d47661299494814f029c8ec50cda19a506a81ec2612079381624492e69aff094cb2842438d5e090a605cd7f1815099e1338e0492c316ec4b04da38912368a107c5bf041d04d601e813489af038c26b49b58e3a26d28ccc725233150e60bc889aa86b170493254298e7e2faaa13c46b057d4e160be85308a6f14dc9c2542189ca150ca0dc6710cd213a2a0cc5bf09c9488676385ad0b562c9a8edc09923b545ce33b82131c792f261e78b008eaf1d5c5e44c1b822a306a127d333049e0bcc196515181fe56027e9d22104612f265e48c9c890f12e433b8213090d3bc67788fd31fca3f8491d8ff098ab31541da8baa9f073e0c8b99150a81b03840768f44a7ef114c8fa4acb9596297a7eccfd920dd3b9625381c08d873b9436153f388f201129f7c16102b63d829f5ceab0665468e06e80e31dd13f661a08fae9ecb02141c544b389661a5c25b8483084d010e0218f649f234fac8654f659f223f7c7ec91a31ec9397637d87110e1e3972772c0e91dc94fae83085f5215d4fa6c07933305714f961a1834121c141a612b9068a7430fb487d4f9f9d6a4e825cacb95219534de69b8f9ea7c71adc3d7481d82ba207204fc09f018d163e2c785a4a7bf4f740db934ea7bb198433884b0a7a70f947f053c98cc219c425c5221a4420cba98ed57103364c72910d221065542b6388870f21594f0e1428648a59f3aac197523f87722e1a756cead065920761a0881ca1bf11acb005083a106353c1f490de9c0b082470250dd84ee4a8a866c547259d3dc624096a6953b42a454e4e479ee2391a83fc6610ce60aea831c6652785326632f97ac8eaf188c30d8c988eab0dc460446e38eaa1b8c3ab503b8baa175c6924c71a8760ed4638923f1531408e0168248a03b0b1c52842b39f4643341a1906282730acc09c501182aa0e327b8d01121ba0f8c868429385262862021cf6500863f7a79ad0231e6a131c80e4d379ee241fc188903a9a475d0469b8d229b4f05846d3535784e20e52808c3e707da4412723d0111ff20f7c8024e079452560c52f4d51814a04846a88e371c8e48ec70350ad825238c2854d3c921a20fbc83f4a9d9fd22a747fc442388b2179c2119356a14b4294854844d2159429622c8453214940f612e826520794f2e14b8a5ea7930fb41f8908ea77317d45bc524180b209a4047442388461f4a85ec5c90b9642f2916d22d2481108e4318422a76f039c06d8f54a76700f4aea53af81265782771c0eb1dc53e7e7cf8f70a7573c6c40c8f54a7530f2405980931ea14a8e02a92a2a74f582406353a380b2023a9d0cff320bb42641f690869f3f41fc7cf91a320b93b9e137827506551b0e3618f2f01b63bc2770cee72742039c0708ee0a7433bdc06d8f349dcf038c07580dd1dcd4e2686185c921653b8e06e8f54824f11a409346c381c6037477146c18d8619143605385a10e3fcc1f390a2a6fb0b1c52e412781f6049a9b6c1cd0ad54d9e1638a62a63f0b1c52b4eb58582) (ReplayFast.packedGroup 6 0x198415c954914bd387e0e981cf1cb901360528041028e2f243e187d1009a26ac1f68d529bd7029470685e71d1d375e6eb826504b2387a6ebce6704ae38ba4d5c0a51cfe355c4d08dd687bf26ac6f88deb07be37ba738c1af215938ce7358eba9c4748a46454e1bab9606dc6b4d3f1014a3a4c76f8d692476386a709cebb1d2537e63398661056e02942098e871c863b4c70a9369279537966a88ebb1af9353614b829b1a9936f60b081671b352b563398661057202942098dbc91b7398c1f68e86909f36cc052804103f6570c6938d85021204c43f687e91026236c12e884e91b7236c3e141359bf2364c6e7937f132a04d20b5ceb102d6051c7648e151da6372c18687f92d0928a66f28a2915aa297a708cd511afa0fbc6a54ddd84ea1b5416b463d814a01047418dd71c66355c7068e371c46115c14c80510c79352e9f88d4b0149361670985cb1c2135f60528d571c1a48c47474423835e35440fd8d7d084619c42f085df0b4a163c75391fd00f201cc2874d7d835e35440fd8d7d084712541f784229afb17842ef85a52a1e3a9a211c0a51d06367c6ab8e0d1d1e14cc2114d779b9a0fbc7384ce983f600046bb83ef1af92b269bf8a29159233a21e4c58f035e4d3a026c0a52bd60f246ee4001809a029402087b90fb60004a224d839ae2360c2e58d84a87749842d2542b8bc251e29c9c1fb1bee03b46f44eb19d62029275dd43b272651b2719cdef02d23a0a6dace0d0aea388a638c711066619cc33082b7287651b4a8d8c7107de4dfa627ce332856096c704416b989e36d2060c16b018237e26d9c0a508aa115c75d42cf9b660b3a9bfc0a508264dfaa94ced11d7a17246fd4ec184e60cb26afcd5f1d82384491d8e7e9a9737946f78d4b247637fa0b5c16b02d237aa719d42b1c6536d66fc815f1b6936e6028804f1b713ab602c93331d59543e03c80730a2d0ab615695249e7b15c45824e418d2254a26dece411c96297a30ec6690cc2187436c4bc9979237ac0ae8db49793056c0b38dbc8c3b4a9c36e44eb97922c8a25dc4bb0c3a13aa79dcc39079a31e2796c051009a3cb479d85cb1e7940ce132825704ba40ca995d57b265508b6116812086cf558c1b352aba5563f32015c02d004600ac1448f6ca7cb118c8eb506da0da4f947d554e988d2143a8ebc4ab2af93ac622684571d6140a63a383688893475c22444e79932418c273419fa63a067c01b4f878e62543c3a94f699ed205840b48f869ed340a40b28f68a60b0964067511196c230d44708cfe9b2b1cd488843ab9b2a0eaa6a4d6cf08861d546a48b72867b5b3c2d585ad0886463c3aa42b3867a0acc7d3834120cd3ef68d18fbd1df14b962d685ab1981454e8a990b8a2df55bc78e5153a15e3d1485593471f8544fe33392e4a0f3346c2d48cdaa0d354b4912918f29d25f0cbf1481d9f6a41e487d90c5103a3d6a7ccc26520d10cf6159833d06763e625dbc565176e1c4c74c454d8e621ce42a651238e26159a888c7331861192e3a3864aa013117c22b9110a00b448c8029008a27b4f1cae09205260941d69b38b60985f00dc74b97a0976f1bdc37e856496e745bc5b98bb697532b5c1bf8afa8a9b1cdc61745438a9a150a3aacba929621d5226fc0f509bd3fae2e28feaa043408489f915308b244f2810c45b20e92f8e810874d20492df65db8be3171e2f0c28e97f916f90e861d08c56a2871d1ca2844df89b24d92147c0d7051e137a83ac45508ba450a82fd05f217e095483a505f84b2098c82f513f88ae117c89f552794fa16ac53852bf87a21ce495f9526a8a30554a289214a95f0554a575291802e4a424e0c3cf1381565659f8afd032e2c4280ecb0d1676065c57c4b4f8c36188c5a750058b8e17148024ae3a03a2b8a9b2c4630a292dce1bb8b72a5230a1c34c8c9920c619e25d4d4b11751012634d8048a2df0dc41bf8c149e1745bc8694ce188c658ea603c21b0d120a925d9cc072a812ebe1ee9138908716e4245952b0d5e3c2c8fe870f108619e227ec73106fe0b8c1e7951f09f90d8e03b8075072a0d8a5c4c88525212de65d98b0b032e2de25bacbaf1712065c5ba4c1d99c2065c60e52758a1a446a804d11b0b964022360c2c10d8132ae2788caa91af1cc438c88d689d3073c27451fd80aa016ca5d4f7d86da0d9cadd8e2a997b0b6436b474594ba2d1c5708b4915762d0a274c1cb09d1110e65e8b7506ee2f0a122c7452eda57c422182449a534e5c16a90a2997b0dfc65e4d2383463c1265ecbc306e23082603c8a912423df2482ccc1032e301a33dc5d726c9101e6918d28873f101c93a407f8cf60f3c03f890523fa0e7a60dcc1b1a0d242e4858cd88743336c65e819718190e7e1cf83a0aac75b6c1b64f0b8346558c78552ffa5fe1db43468a5e8963560c25855939326442a9a0d08526813a9638787031d49564667984e49d4b1c447528c0e903b037c40e55838cca19b436b4f159e2a6022842d08521ae0fc484a53b5807a4ed46e2557b84ae09848304fbda346036c79b4ef79f7a57ac77b534f814a104c9a7544f8c0a513c3f350d9a0fe4cc40904f6584c2098c86c4d359a6a30447b28516aaf31c446dd8332a13f1b549704fedadfe427c1f18fecaad7002c09083230729492e925956aa5574aac7df556f9df2172c78d524ba45a492aab5d22d205555a61db95eaaac3)) (q (ReplayFast.packedGroup 6 0x1c442ee804d002e06d4167893f1aa20ccc6be8d4d14be168c169849914f229d4535890314dd0b4e381871102f60e34ade912102aa3df2167c0af009a06d437d801700021c0c38885dd0bc218e45088423124e0ccc24c81fd003a4484752889b1c3e549caa294510679013633987110cc2030415d804d127e35441998e331af90136339866101820aec05787110bc22844199804d0fde556c71983f8809b1c44339866101820aec2f08a110666177431c80af00021c0c38786fb0c3a06a4607804c818306d4057c0af01810ae69a783c8826b18846b441199db638042e38ece815f02bc00087030e1e1c4433086fb035e303c15c8119026a1b54255877b0b4904d60578001057203e476593c705a504662f09443026a1c4419982cf093204647478d1f1bfd0b3e2f094430e220ccc31d42b98e221bec38780010e0606bc60780af0bc2510c3398017118e169209ad4c3126a3b2a057c6730cc202bc09a82bb127e384209acda100021c0c38786730e221bec0d78c0f026a0ae449f4135815e1c441998135071a1c3c00087032f560d5c42740af859e178433986610576284405742cf80021c0c38786730e22178437d81af181e02bc50882b9802e50ea057cda10e220cc2026c6730cc20ae433487030f323b6c9ec8e4b2a4d000605782cf000201349c1836d8daa252400b85a325090b3e000804d126a0db44a48e1b059d0db633086fb0f490b3e0608001009a252408182cf1cd624d411d8eb70e221784a2181af19d5013602680af836a06cc0d48708809b00041b680171b761c442fe832d0bba198437d877b25920294209880d015e06dc0d691f91a96520c5278dd71b720f7c0a380a500822f243e187d113561ee43ff81e91cb201341f68105076e374c0068d52815f00041b680171b7617f42ee86610df61dec96485a10b4639ac0528413101a17841ef87951b1e02bc060c01d037102be6eb80bd0e220cb424c83df079617740d792cb2b8e101c05785470a9643348148b7d0e622de46a48e5a815f1264388832d018202bc6c99437132a360c1f693b501c237da2fec36d002e000413a85fd036e06b40bb927d027650f472c45fd86da000400b82752af256f416944079d1e37fc7338e191b5e378c0fd8dbd04ba4ed21b6c36d1cd60004514840726aa0f7a1e4c0a508261c4419693f11d7637acad38b971ca50db60008e6b06da06dc0d68c1686db17841b69443079206e21b6ca29080e4d5413a87030e221beca3083332eee325c1b644078cd219842ee85e10dae3a4c76f84072b1a0ee42a38d8f0bfa2c2a514c5dd29864b24ac649959a4e373a3d2c0171bba1dea081c10108de3aa2000c0010f4a06dc0d981031b42005c514410380021e9433086fb0ef606cc0db87ef1b421774b4395fb0206119c518410382061c3c0bb827907264af43be47a5800206cc00080a5082619a433886730cc217840db81ad0576265451795e727be023423994bd0b4a08acbc787a515a926566d08001036e39ac4ca86730cc20aec514d5cb1c2126563398661036e0aec0d687110bc228444ca92a70c5a0cb431ecebb0c79265633085dd0c7219a436e9355109e37c46f483e11bdd04d63398661056e02942098a28800338dc09a801700021c442f093c704560cccbc38da0826b38dc000854b026a24fc83f80bf1ce124fe38885e11c1a08ba09ac001132a198433481350db652f449f8e6b0ce61c4419982b71bca365c8eb49958f5e24fe6d08e6b000224fca15907f017e06bc2a590ac927f198438883330ce6367a09ac0010bba11ccafd8da0800338dc00040af814a397c6cd8e67127e3822000cda1026a108c057823b0e22005ca1583330b460e34ade95bb0a1e58b425e8001035e3842000ceb1059e029420985dd0bc20004b6d8ac9109f37346bb8e3a80030cdc1ab8355028e38740008ce91ae102be3888135002e108ca1583330b460b3c9c98db32856029402085dd0bc256f46da92cb018e0244b6d80af2b8e1ee43ed80cb1b05108e00b8a4a826b368409a86730cc2213c0d783c9057650ac2118d4a909f04d46d881b90cd219849aa87a90f5e1b6c255953b0b4904d61678db1014a104c38887ef1b664e4c1e48c71065e566424c8c4f026a213caf18d851b26349c14b81091b3226543e44c719b6239ac3f7867326aa1ea45258c7124c206bc67385a49b6319a43308db11c2638de0d481b50e11364eae18d929b631b646d84e138bba49a431c4c17ab9605dc93e93f10276305c72c4e07ab9636826dac6610cd21b6c33982bb014a104c6a88e0707de36d26d8c0a5082636c43eb97ba98e319cc33082bb0e221784638832f045e3aec1fc4c718ce6198415d866914961b6ca158c711b69292e38885e114220cc619995ae826b1c44198926f02691f5e2ee87d714953836a15832e99d70ccc70987110bc2510c19985dd052202fc856977709324d446c78cea9b6b4d3c05284130bba569c6f58e8f0eae326a675cdef03f636d2525c5dd19d50efe1df8a4a90833a1c7218e631c5a38546d58de1052e21026b2cd651d15367e15b8e129aaf3a1c73183eb1c850fe6388832f07f24d3c05284131c6e367c7068d572b4e420c7294e17814a1c442f09443036235b470a92271b5535960528ed91aca48ec70b4e45a69e169270fce451cca0f9474e47098e061c2470f4e2f8ce6) (q (ReplayFast.packedGroup 6 0xf1e5818b2f15de065c59243b387fe10d21bcd76118610db647b897486cf199c33786d686cb508468d403587a2294a017c02f006a123c3244357a83e4feca078c8c833f55c40cf435182ee0c8c93e43358d1e2352198d21726b50c261bb8b6085fb0ed427e42d39e2a139203fc3b900fd0b46a6586de859f1cfc9b642b98ece210a153c101213d092e06d83c684770ee4422407d877201f2117c3b522f5055e1db8560829f1a5417e41478e62365209ac35112610466250955e820b0a9cab040c182423bc205ec73506f102be3948308803b00749f040a5807e18ca026c76723d50076328864e802f1c9c43f401388a24c8a000c00100f201d42bc8dd90003005c00080a5082619c43308013222e2ae47698459015e1adc026801d034a06c47438de10972358c0a780950bd23af41b2849701ce58ac6e587cf0fb2043c3ff8875030e062427f83990b523a6c0ea8ed0803b01340098001002e05f405287030cd21c3cb0393c719e614c47598ebd003a4db46f087a9268e4f9c6c387090f6502be0008ab91da6005c05284130ce2198405781b10972358c8a88119092e3af2057c0011da6005c0be80a5082619a43388dab2c0e4f1c2bc87d719e611bc75993dd1d7a04644cd84f709f213c41178d0516c233140b1931109c616f405e4013802e0004052841300264f749e481b1034e0ae409a40138002445c7648017014a198437d80131da602bc0d887811ac601340a7894906ca3af40a38dcb092e1714027815f018215c4082414f8002055cae58d56815f000488b80131da602947648457008236ac057853302ca030411d8d63092e3af402686d51c860b440ab80e51a02372c0a795ad141622720a7c01702de19842ef957704e20e4ca15814f1d4508ee0008ec91b56059405285331da6115c00b8041034e08ec6f08df9021224fc09980bf0fd257dc716824b0709004e0008ec9002e029433986610bba1bec31c86b7002606940d887811d0e37846b18095059e3af424b80e72c561f4c3ec8ed510c621d496482d31c860aec2b8829b15410b3e00082ce8027184c0008ec9014a19842ee8dab0a6605941988d63009a1fbc9648ebd1c86125c0098c890852096c2529485191d0cc600b93e7009a177496480010f52355c00b87030e2217742f095fb242e5c8c1ed81cf06cd0b4e0528457191232346438c8f083a13fc2e2871b0d0a1004aa342b9800224d495392f30c5a09cc420413580023b4c052841327924f7424a8ec9002e19c433085dd0bbe36ac057853302ca1c342248eb3009a1b5409a824b97260eca11dc0170002385c74340178002005c6fd416b8bce289200bc0171516016c75b8057028e01640258001014a01046e58e2d1d663b4c0ad825907fe17d4a1f87b882af0004052841326d238ba00bc0011bf607ec00b80a50826581c9e3955d02ae023c679846f1d663af4a94805307fe152c6e5815b045e4f740b5422f80a602940008ed308b20104278849706b2358c43587b904c6097c19a8e431bea38520b5c0a500023b4c22c8dfb03f619a433085e102321b6c117822b2cb205ac1488d632b96325c6eb916c845f029422c80010082104c9b48e15083e097c9b5416b800259640e04157814a0004aae8ed308b201042ee85e102ae05e40bf81731b56398c6e5810704ca33e419b8341049638b2082c0a5020a106c69693b11a0d04160528459008217743ab8caf1946327464a85e30c32376c9564017814a104c0008017092a0b4cace8ed5057217846fd8ec903f605a42e38ed104763acc02981350a6636aca6e8b5d1c622fd4082813b045e05aa09ac001014a1f5c51386d504c6390a00bc00105a6567405287030e1e19846fd8ec90b8e3b4411d833106ae005c1b685331b5604d42b3436d814a0004ace8dfb1d92171c768823b1d660ffc029816903f63b5422c804108261f5c36a8e4304c601c4428842126d250acabf4357800237ec76485c7014a0d5c2b8841b1a5a4ec488b8d0686af029400082d32b3a37ec76485c71da208ec75983ff00a605a40fd8ed508b201043eb86d51c86098c038886110a2108444e861708690cc600085dd2b3a37ec76485c71da208ec759805302d207ec052804101821d5c29985711b5618cc70a95cb11b50b4e15c80011da50ae600082b9059f1fbc76a42b98002567209ac4a523f104662ee87571936109465040c18bba56ca057c5dd0c7200040528ec91da636ac29987d6809b3b54000c00100ea01e42bc8dd9000319842ee86fb0002013405781b70366030400b877b1b764b246a5836d002e359405285c91abd0306000804d036602bc0608a2f12920462060c04d036e04d2057c04d0366013405781b7057102be057804d0002198437d94390ef61fbc76540af809a06cc060804d015e0ae670386730cc20aec70840c1815e04d43f780c0826b1c4437d870f00021c0c02681ad181e3912060c0af0ce6198402682bb0bc228442ee86391cd606b433487110c3a1b74196862d145e18f2057c1b7009b000438186690e2219842ee86fb015e013406080171b7606d42d081a91cd61decabc82d32592126489087a1017a35942d58bc3242a2dd2060c04d015e030416781a91cd60b4c310813512920ae2169c8e3192e485c8908bdb18f90b3e060804d015e0004381870f0e221bec49a934f0352303c2d2404d815e) (ReplayFast.packedGroup 6 0x2bba1a1c79f1f4201b43fd90c102fa0d0c7a2805501e245dc679808f217242bc23590ab0d9221843fe83f6868703241a187fb218212a4262c46f08d611948a944a980da438c1a1879f1f423f0c02d90af098e12a43fc83f791d20fda254c7e110de5864a4883591e0e42e425490aa8687293c0e28f45068642e4262940d0ff643043cf8fa100da056408392f5215e016c23286071e0e51ccb0c4343838e428c3fd90c102fa169c3cf8fa100da03fc2378cf32746023c8308343242625423fdc7fb1f8606940fe88aa8ff71e7c7d0810f2d0a1fd43e8880115723c1c04a87fb030e07447a29203076e4262455c1c51e8a1e7c7d0856d0b4e01b47b981070b8a42e407f8aa51156023a518c7d110022ae4783801f1e8a07443fd406d80da28c4168c2d11fe51fee851879f1f4202543fd4a3180da1e7c7d090c503663dcc407d1c921311fee498909885a307dc1b78f9e813f42bc97784c103a64322036c089010a02348438e2b04e209e483090cb15123fcc03682d1013e42e43fd90af101e125486284af21562e541ff841f10be21acae684bd2b8a4bba407d0b904f20b44138903f010a02340448e2b20c2431412881af1f86203c0b081b71ee5203e075803f00a21f0c3dc880f0fb652447a292cb036e0a447b995f521311fee8438a891fe6027c85c85c90b9643242a390c0813f01b4046809f23ae431204fd08700da12a40468a891fe6027c7ee90c4813f12f4138827921560b4481f803f010a02340448e2b20c20144865825125061abcac3809f14ae4b2c7e18f4528ce1f7c42d87c72b9a056c0b490af15aa3e82168d0cb08ba116422990b9215642bc95c9585080a0b42036d08715123fcc138903f007e021404680891c564184028827921963c1c3fd806d159243240f381e103d23e847e18f4515fe117c2298a3095ff038c1288085011a1ee4a3784d70fb642e424a9619097a143a564d08715123fcc2e393c7218101b67f9806d02b605a47d090c103ce07640f190c91f86153c7a290af1f222bfc26392b1086d1fee8518a891fe63c1c0718271207e00fc042808d011238ac830820300a209e4865825115923e840ad8343046e205c40f87b90ff6117c22c89db218242ac577c9251ee52b261288085011a0224715827904e240fc8308203007e2a247f98f0721462b247a281d71f862bbc0b490c115fe1f4c40d82390a9e3e4257fcf0711e257b2577c251010a02340448e2b04f209c481f9061040600fc5448ff321462b247a281d71f86079486480e321962bbc3e9853f0b8e172424a90c12172322c3c384bd104242ba577c0510f8e531c22f90af15ab153c8604ac981c6418402890cb0126032c3ef881b046e08e41a18f911f42153c86081692fe12a263cf8fa104e240fc042808d011238ac830909915123dcc55488f1157306d48624aa59ee6112c237846908c64304855953d215e05941ff84c7086252844364a8b8722185c1d9479f839a072c7a28a891ee6015c85181550386073c7e190c9021202640ff90990732061c40188050fd61f846e29087151612f426284c7217242bc96e93650f3e4bc41d786dc951702640684a898366431253cc545094129d6238826c819f09940674a5781c6037478392cb1e89293e0d28f72945315445144a4b82fe226a518d0c10a8e42ba514c54507bd12a62548bee944f1a540004a11a76e4eac9db93a8932b26540c794d4936f4a947c449af8b9643ca4d5c5c90b8e43a24d3cf231df2171c78e499b85fe064c9ae4995818a0a1ca3f497f935e2e024a5c6910f4623f249fd171114a224ca048313183d24d634586430ed90ab607c82ac92630e648d548efaad2003246dc2c71595235679f83411e511f5e13487d691a7186c30a8c6e8c3f2c144b78b00885f10bc30f88c891732b842978b349157015c987479b87b21e6a104d69f04122a9476e489d87722a2243fc3b925f232ec455864d251e4a1a43ac1f1295207b2427d0992d7a39b47a694631e2121164508aa09087148c62392249083170c1644245aeda016c122440988125c3a406c51b0fdf16ac5c447d987724cec2c047d7a666483a3d9c6a311a51e9638f837f1f0d10963d2842516b2188c5ad47a596a62d3c5a846dd93821b723d0c2892a191e0607084c312951dee20b8f8c89c711ccac184e28e2b097c8244711878648fa387cc231a32065c6344709826e5a8a200c69508011c0e71e9239006d1bee1e88af08dbb2bfc1e68b12829f053ca7146798a325d4a339caf312fe2d22338c735281519a69be8b468cc33c9452b4651980223bc640464f95de5cf457b463d96de065c5cd463b96822c4c0cb8afe8c6731cca0e8c2a80575f7c24c4001800200aa2a1c0010a850a3e000828e8c5b0004779462180024cc230ec00129dd17fe00094c88bfb000493345e1800253fa1b5c00106d504e600081388157000405545df800217fa050c00101410abe00082ae86bf00041af45dd8002389a2d7c001134d133e00084ce85f3000417c4567800222e22b0c0011ed9157e00091ce8153000405444fd8002585227cc0011b15134e00084d280d70004035432580020c921a7c001069d128600095f889330004ab2448f8002157a224c00129b510a600089b6884700046c0441d800247ba203c00123d1100600091d487f3000433c43df80021c521e4c5af1765)))) (q (q (ReplayFast.packedGroup 6 0x1243fd8191244a19b43168bed17c2065c5bf44858b2e1212407c3b517b91216024880f1d76190462a85ad090a21643d585b522b121663fd83b50c59121602484f119561fec1da8484901f1e7c5f247fb80922c42388c7af0591012675d829107860ee44078ec50092165c5c287fb0e461c42024c3b907863aec2428b83009216e48f9480f8a464a648d9868b07720f0c0c88b1b170e2db4a70890f115a602c5c747fb8d161aa42d6933d122221f444091ad1432132a3cfcec524791b1e7628be48c5b1214316880f17222eac5f292c10d5216b4278878b123e248444087bd099603240c885d103ee16d443a44859d761a543fd880f173a167c24280c50c821b1c3cf480f87722b62363c6c7193118b631687fb93520ee44c5462d9d761d9434a8001032216e4316479f8322246231bc51b08f24dea024c6412d5211a406288e710b20122303c5ab114e247c66385808aef0b1c262c2d500d90be63a38dd105f1083e38f83c1273d054e2df820f248650040a982f326e512ee453891f11e512a634593f288c7045c2a88a7880bf017c7a643f786060e52093d32d00d9017e02f8f37024e06d47ad412780be3cdc3cf8f27024e00a403c8426824f015c79480591e7e3ba41fb8f3900be3cdc0138077024e0c0cb228462824f015c79480591e7e0fdc093446380b63d4c7a8844d00ae3ca40ac8ee90c6e00e43f387ed0fe221ac3ea8865111a28442318f570a6612ec2bb83b30a3e24ea231c05b1ea60ffc22680571e520564083846329a61254b0184bd0861118e02d8f53089a18dc7a480591e7e118c7af85f507650fde14e8aa882974ca4099405f8296017c093d3011e71017e0a580571e52056c02d8f5300b23cfc03a8077007e094c02f8f5109525f4c7938aa907ee0a443f68127023e3d52254c0591e7e052c02b8f291dd20a7455484c480bf016479f8253007e015c794815b00b63d4c02f844d09523ba48d1829d0f862aa43e88f271eb657b40d68f2a895312a4793814b2fa512a602c8f3f04a600fc02b8f2902b6016c7a9807500e601dc03c8aa907ee0a443f693a7023e181c7aa414b80b23cfc02b8f2900ea01cc03b807902963c9c25491a301d23b8c03687fb1e722aa41488607274d1fee011932f0c0f12ac7ad44a98606015c794814b1e4e00e43f687d50fd200f40ad805b1ea6016479f802900be4c147af87fb1e72181c3e195dd00b23cfc12a806d004e01dc115944305223ba42548a108c0f016c7a98029089a181a3fdc30300ae3ca40a58f2700721fb4409803d02b6016c7a980591e7e01d403b805f04a6327c08f91f71dd23d54226963d1ea1052e18180571e52056c31b8f4900b63d4c02c8f3f005201e41918f39101e1fec774829d193e15d4408844d0fa63d440a580ba901f468c3fdc1b71eb51b4e01c949911a118de02c80571e5223543698637082e3c9a31bc6370f3f06cc7ad46378c6e3cda37cc3eb00d91b4e3698f27061e3d32369c3032fa518de1f68f4c8c0f57747a844c5afa63c9a254c25104aa01b408086d305b5118e2998a4b1ead0fde189803886870c8caba42d187fe0104029825f00e2218442892eb09e2588a124c3b50019028ead287f50fa2200407188ee813f5364a33406d81463d1404f8ff300da43042e3824880db027c7f980a31e8a01b485c85c9049343240f4851080db028c7a2806d22ee05e40bf90871ee609244078fa08493027c7f980a31e8a079412440a3813e3fcc0518fc305a207647d080dd213243140d681af1ee63c1c04992af069a1fd41e0958e85a3027c2888ff2826b200c3fb941a8147027c7f98da50fbe1fdc051941b1f41028e051809f1fe6393c1a183f703ce43241689087026a118c2e390c088c7045c37c8a2885a3027c16843f78686028c04f8181019207c429b855d1c9e04d42aa895d07bd0d0e051809f1fe636943ef87eb1ee60584ba783030686533c29b4343813e3fcc0f38249a19217242e390b925ce430211cc3410401028e04f8ff320ba027c7f980991b4a09248308343207e1f7c40d8253040608e439d80a3066e20441fb8303288e23c40db90c487ef05dc036838a81471f7440087df0fd6027c7f98e4d1c923dcc0b0810901465d3ca4f81870312146c1da88eb079a5c0a1a1c09f1fe636943ee88010fbe1fac04c821506863dcc0b0810901465d3c0c383b505c61cac1b883cd07e65b8418a4343813e3fcc1a1832320b90d0e19b91f91f420d04843817712190926830809f1fe636943ef881b0fee18dc81f82011f42092400a8109046e3dcc995832323f1092604f8ff304920f2c2884249813e3fcc6d287df0fee08047d087dd10021f4406e90a320ba079c864809f1fe601b42e385c92132430485c846f008e23bc07d8f068403056ca34409f868643240e48fc30f3e3e84087809f21825a143fa82012172074c7a287f90fc20264a0680cd09e228c2100c79f1f420d0c86481c91f86043c04f90c12d0a1fe443781d31e8a0264027806d07ee112c238846908c642ac857804107fe0ecc00d85ef1f22080412443f7868643242df80ff0f3e3e840e48fc3021e027c86096850fea143c24a8a30813f0d0c86481c903a601b40be84c5013e03fc315808e813f0d0c86481c903a61314036809f00b6438a04fc3432192074c85c940d0f3e3e840e48f45215e454c04f844f1332) (q (ReplayFast.packedGroup 6 0x1a741f585710e3a3e1c4f38a23281228ca1f5ca0513b2147c503436b856601d403c85790f46016c02c805700ee0e541ee90290e8e448a17cd7bf0e621662176c0230052217417c424d849a0aca167c68100b6015443e88bf093a601c05882c109cd0ace0f185c10f590936522824d146e0a3e355897c849b1e8c5248737049a27cc5068513233a287a126c7a314921a9439b805b00aa4134c0489df0916287cb588a0c84230dfc1bb898683c7016c02b807500f215e42b140d580b60164355966881a71a8c8ff40c18b524a82053c7312a5e0ca2050c2d52da201b2000c043018a45742e180432606589c0ee81d1209a1d8c35a8481111a1a54000873f1d4224940dc4043805a170c35a87630086120406980a12606140c34984fd0486035499c87a32e52029c147821103c6030475d8241041a074427482b284830ddc1b88ae4841b435c86885c91fe9078e02180a10b864c0c06a87630d6a034c121869326725ca414792a92912589c93891cc81830bb4196404383c60304021802d26721e8c5b08597114208340f193390f46165c0218b6111421ad49768c5a841b540c55941e3805a5ca40f1824128ae0ee41064241805a078c1e680c10482093494791b1122a214c1f98377119e298a126d2e9049909060f180c1005a2994a818b6683c7078c120802d2e520304b1383cb16021c641bb82cf078a0dac99e42cf87e6245c8be4241ae522c3a0f1d7291621030612080c103c65ca401682cf152e2a3c8be836b921e22b4c058a90859f0904016824d8c9e298a120c0c103c65ca4016824125d24a3c48a9430848300b4587873506ee36a448788ad23022c12060c0c12e520d84aca8b6683c70304b9494572e52078c1e283b904822a3a0f1c0c103c50906016873507d60f141dc93c5121e22b48c08a9083c700b4b9481e3153208360cb951a83c70edc58840c181421e8c99c40a180860d84b94901d16c1010e01686b52672165c976804310824d9a021c6b705aa121c2e183610d6a1d8c02192cb018202845c5964106d65062050d2cb0d6e10f4223899d241a0284b6086b72716078a060d2cb03fe02849068ce1230d010e2e186b7101e0b54b138487008607fc0e881cd08e2593c2238ce10c72109485b90bf0b8a431a021d3390d6e1fec1208775008617743bb85c3101e0b5435a92ed0e7e589c243802d06c21d8c06093c72c0e585cac085431ffa07740dc9439177e078e54e934109ee17243ab8ff081831adc16a88ab03c6593c21e84472c6218e4060820d2d82145c3a78acb076e234c585420d8d6e0b541068ced1fbd03061268ba1237a4ef404284cf018242f485441e38a4a149c35b81e3029a155c0ec8b8b283213b40dc8ea12b1604fc1679243194e23b475642cf8d6e0b5436184bd049e18e48b990a5064608347f28f2f1f7621947f3420d841a22aa0a9d0bf0b8e431a021c6b70ff6090499c877505aa1ad4976873f2c4e121c2e183610ec61c4c0a982cf008615945f388ab029a05440ec9631037218e4250813f0c420304106c6b707da4d042e3820c80870b549e396072c2e5604126804303c6153c2724043a78e15ac21e95e71fa6010c69b85c921090b3e39f96270b861ad40e682cf0aca10f415f4471a78e4052120c6b705aa589c24385c3048218e423881ff03a2073442b958119c2593a42bc4bd10ae42ca238c6b721764f1cb0395811cee06fc0bc81dd2b210906b1385c306c25cf49218447280209049bc93ff08e242ec0e8941890af13dc3ab8f1e90831adc4508a5b2e122c123a7d0b7077e431a243c73f005a121c35a86b70ff6170c928954307961d3cb84884107825cac56c4841ae120ddc16383f310ae22b4c058b048e9f170c35a9251090e00b452a864f832e296a2b3d72b15c9121e53186b50b861adc3fd84872e562b941b0838d2e5200b416383710ace1e4416a8b0f079a41f22b3c02d06e2170caa183cb25aa2c3a243c7990dee4b7a016c5c306c200b43fd856716c2121c99c88a11825159e2e1802d0ff6121c420836109732bc44508afa890f1684a8c43bf8b923faa106c6392102236c87a420b8d6a00b43fd86970ec612041fc8361041a00b435a92ed06c2082c57d8af10ae22bc480e871d018a2bdc9158a52841700b43fd86b50902170c10584ed0d2e168ca2684b884170d8435a802d0ff61a5c3b1848107f22e842e1880f0e7e589c06a81e3077e140426c856b0e263a5c29385250416109c2d18486877f00b43fd869709024952016c73f0b8600b41b0892715f90686bc89362805b5ca41b08aeb15f60ee457893fb0ae2243c4498835115a00b456b837f2e5e35bc37185e715e900b61b089510e7e589c2e18137005a2bcc2b3918f033a06840ec82f3185d00b609b83612e522bac57883b927f6243c456889315f615c438c962707961d6425e851b11aa14e42928527025600b4376874f0c26500457b861715e900b638c875927f20efc3278a53005a3b74b4f48d586c22bec61985dd15ee0b7c9fc47fb8b861ad43fd462d890218b2388c5c30e21234609b8eab07bd22ae84a90910b8e3f82446c69b050a0fe243ac0c51ee121961ff809e90b30ed41a6480f80aa016ca5590f12a1d1fee3d792648c5b1a6c1fc4485a0ea1312024c0490ff618b440784850b761c42242c62d03221214aa692248c5b01243fd83b51772) (ReplayFast.packedGroup 6 0x481450f416b818e05741b183d512b10576025815d07a225420aec07700ea031c1ca804b0f061ea402d805902ba2b944c387310e3209049ce944920ca439c3a889a30c2617d4306899e82bb012c02a87830f52017c03b8075018e0e5403f80570e4a0f0c3b78909122a45d43df897b01ab0dfca088fc51f4a18041fa40c7818e012c0ae82ef00b2015c52285af205228841b79311141d031e025815d01aa031c39889cd00fa16bc50f40c781aa012c063807d214d031e0ae82ef03c618ac02c805706d20dbc0b580d5018e012c10282fb143d08161dc96ab07ea1c6437394490c8a1d4c2e39404818f012c4e687192892031a0f1c74702b905ae025878301aa0a520aec951009603543c183dd138201d402c805700ee1ea41c9906c81ab01fcbb2867702ba4f5403b80732fbe012c3c1802300f205ac287859f24a624ac06a416b80b601542dc964082bb260403f93d507960bc49ae804b125e25a41e2868d23f61dc206ac07500ee1ea41c98f9e8137026c01140c7a302271204dd7fd2e561294365950e80ff063c0c881e30b4e0604025809b00fe271c11d8a2080ff169c03f89cf1eb2228c12689cb05462c2c06a89b080ff0f3c31888a90b7e01fa04dc1e303c2072401180750a621d84011807500e6016c02b807700f2593c4bb85150a1e0bb4b9592df0b460e2c36a8d4e80ff161403f89f8809708444c240278d0e18da011c15d130a026c063804b02ba008c350807300ee0b6c4b4806d1dae05ac4ad802709ee11e44af82cf0c0d05ae03c80c524be256403e89810b4612ca04dc0c700960574011807300ee026c16d895b00da190476b409b804e257c2dc94aa804f009c14880c700960574011868100aa017c03a805b00b201dc7c1828f04a611dc27985a71d86452c04d97210c2617d44b9860f12a20d041c982b281371a843ad88df11ba0e3c8ba809b040a5ae49c69281047e0f3c40d8282804f031c025815d004601cc03b82dd05a5008e0b58321147a1d8452180250046009c01489ef0d5216b48ce8a1d12ee4b7c4ee8a09245e500c66687390ada0f2c17689ba8643290c02d80250046009c014805502d627bc7c183210b6a2872190c07d246e272c1e283c3031e24f4b4d89a282bb012c0638321243a05744f84321818e015402d85c11f050b4e76b806c82bb170ca55404b8096016c02a941912bd012e0ae804b13010a3e02a805f00b6015c169415d82ba031c14742d3ae4e3eba14ac985079e2562147d60b00aa017c02d828f1f0616d44c2896900fa0f444ac925312a10a3e89884c3225d05760ae85a703c5094e02a805f00b6016483784c320e5057602d80c700aa05740b5828f13fe3e0c02f805703aa07849ba8ee304a6130c7d88fcb28361fe43f08dfc84a701d402d807904a6452a147c0c711c9094e2e5828e82d716fca55415d818e057402a805b05a6016403b8079248618fa0aec3cb018e057402589f313d2504448d92350efe168c2d089d722e227aa025c0c70d2223f498080790052109c0128075027e015402f805b00b2012c02b816b01c2130c7148faf20de44ec8278159020e115412987c90a660a3e2bc914c82d70a3c0148079084e4c048a0905300b6452c02a805f00b201dc03c863f22b60e6c0b5415d818e015402f83cb00b2015c03b807912be496448f891b11960c844bd815d145a0a542618fb120e60d044df80d50c7e0dac51c429580b6016402b8fd90bee26fc06a8a3882bb1eec1e5807700f2057414a828f0c7d0a5602d80590c1a25ca0aec71911961d6c063805500be016c02c804b00ae01dc03c85ef085e4d2c31f8fb902ba0dac494834f0736452c07084bf264e1f143ef881507d60a5497f43eb818e015402f805b00b241bc36f8027052235fc81a94430f4e3c6214ac05b00b2009c03b84b70456297cb9a829520690e6e26185f520e50d3e1a788c886d7185c2fb834f8986456a190c3cb24b2246c3dd891d115a1aa402a805f00ea016c03b82b3064229141a78a3701aa0e4a1a7ca2b0e421a1403a807700f217bc39b863f0dbe5b9466983d513990c861e5807500b6016439883210e3253ac30986df0c1a0b04b728d4707720d3c9af83d513910d3e9cd8a248643016c02c8a2d2a624d7c309860d14710ace87784c321cd031e063876904221ea2126c23b2502228c4e342118b82078a063c1e3049a031c2e087a8818f078c15980c70f4601d403c857906421d842d3807712ee0bb409c83930dba49cc108832f036606b4be543218272063c1d6413980b6015c3839122818f078c15987a30b4e01d402c805700ee0f2c0638139072a084417b90288423016c02c8211142e265c5b987310f12247445694f10c261834503935f1409084619087310f122474456821123010c8647089c282731a4403a802700ee1294178925307261c2419781ad2d3608aa063c1e305661e8c1b58691094a1684b958137079601d403c85790ec2169c03b80c7025604e4190836f07260d3c06a8519073615c438e8539111e225c8ba89012822332c9af8a3a8737285c50289d9140e2714500871b08f23514352867b07364bf2190c05b00ae53dc891832c82730164012805729820c8481483dc818f1a4425285a12e560f2c03a80790af21d842d3807300b6008c01483dd01aa0bbca32833306de08540ea81e12a4606e424980c70272))) (q (ReplayFast.packedGroup 6 0x34ba026c42d0b3a1a6427686ab09062754b37818f29aa0134a71948108021c1c05f849308161822241c4ed085a167418196cf071a155c2418d2f097632c42d1966f21aa0ed463c44bb8b3a30e4181838d0d3232d466d804d0975120e2ce88e10ae230ac2418c0526c6500c30994011819120e2ce966f0a3e120a276c59d060610b45a085570aee59bc28f848309d915de1818b6911c230ac6028561920630c22abcc2511c2346a276c303071a30e425dcc7907ba5a4a216c4bb0a3e167421684ed1682149e59184ad895a2d5a292c387044e300a276c59d169912ee2ce8b410b3a10b45a6857124a6167424184bb28062c8a25dcc85199212b62b8890316be4d4a241c71d0ae25cac2d180c5095a315c2418bac895b3484b6a929e885b16745b442098d321d8425285210a4e08240b54081a33a0bac2168081079e149428f84ed0aae1d1c28f84bb079e10b42b8852f0e3a5044256891d06de224c2648adb199a2b822abc51f079e0e5c216859d0aae50742bb4557879e13b2292c2eb233a020425d83cf085a16742ab85610a4a2b941da8a13169255043c68c088ac30f3c1cb852f283a15842bbc673199a2bb22b0d72b15ad155e175919d010212ec1e7842d0e8e155c2b8852f0e3a5044256891d12360dbc4499235099222e4aa08adc8aaf0f3c2928ae5076a284c5a49541165d1496b9584ed963e33345a444c98ec21784b829464897716ac2d68b270b560e5c216851f097619cc2d585a70d662c645a28903168512ee2d58b488103467417580810b5616b434c8b07009a2c9a040c2eb233a0204583842d2536122cb4e83cb08862d24256c7312822512c8c0408185d6467421686990a36020494d966f09165a7402683cb199a19441e494b126210206175919d085a2c3c28d875b0e6215c438e83c926222214406802525c60dbc1bf888f11ee0f9c16f80810a7233340958975065e2622216cb35095a2cf42168b172cde2c12216c42d2d3a2c12216c7310b561a6414884bb1102132421685190e26007438f94e3170d13262d586f305be4b5c454863109da2c1225dc4bb164a0134582442d88f216ac34c8b0515be122ca71804d06fe1c7c5788707164a4f3c354842d0ada4ddc95f44ad966a16ac1e786311152132458b97ed196e146437286eb1236464459e83cf0b3a1a642928adf076a48641bf84ad04f61954a728d468a4b50743b08af10a431d1c2f044c98b3a5cac9cc851f0dfa1c5c59e8adf079e2cd42d5941112364644a0e87310c62220c11786f12432505c2b68b2515e215fc32a842d0ef901360c78287009910b6216953509922c5c27785a3018a5cda28fc5a318d9145e8ef85a1032216ec37e859485d70bac2e0919d16c22cec8c288a12c224072175cb3b05d6148467185a30a2e45c458e45178a2e0bac2908ce30b4622a42928cad0a3e18c2292d3530ae22d8228bc51705d5147e1e583cf2536310a28bcb610f5a5fcc5e591d31a550bae28f8d050a3e345c2ab8ce30b46324c59a85210d32145c1758525197d0bae3ad82ea8aaf0f2c1e7929b18c9149628f85a319262cd42df87ad280e1bdc68284e12631148629285ab0a3e16b465f8ce30b46324c2908b610f5a501c37e8d051866240c5ac452596c2338c2d18cad19fe147c68b87ad2fe64444695890316bd147e2d08ce28a2f09ec32a865b0f164cd448f4483876a0dfc5cc407b80f652fc06285a30d325104241407b818a168c930807b11ce531228acb170d6e1e0c279c7ad263513b61e593a514b510f60c8843c89d31e8c9c844e7826e0bc40ae85b689cb1c6c39883cf076a0b8c1bf82fd045e5a54a8f84ad02d2214c47b821907e653c40748627261912fe5408115156912ce9cb8ca4895b0b8c1e783b518963572245c3d52535121e0b9832088e3434c2e390d6888f1adc2bb40238046234221ec023108510be01187a0884f008c381414f8046053a017c023005d067e011819e87d7008c25641038046040a1dfc02325b90e6e0118c2e871f008c5db438b8046348a094c02302510dae01197d086d3008ca8a436380464b3a1a7c02327d50d06011931c809b008c0264321804637ca17ac02313490bb6011894e85bb008c5ea42db8046438a169c02320850b3e01190148567008c41d429580461582147c0231e090a0e0118ecc84a7008c75f424d80463ae211fc02305e908ee0118ea8815b008c0564211804649da102c0231d41078e0118e9882d7008c74b415d804639ea09cc0231ca9035601188e2818f008c71f409b804638f2047c0230c9101fe01191e6806f008c01b40798046023a03bc80b0ce101d6011887080e742f4858405ba17a42d202cc9ab135e43b202bcfb31f2a172c7d840559f120d347d9404b9fde0efc7f440298d5a0fe2012d47d0b99008e02a80250b4601cc01180790a1e01d402d80570af2593a012c05900aa01fc03a8025005201e404d813f00ee261c4d9804b1362320c4998427078215e466b404b8136261c025852f137901de4b380550136253402c807700ea015404d838b004a04fc014807906e2109c2bc8f7680b30154011807500e6016c03c80592e5615e4a91850e80b301d403b83950c56016409c92ba80bf16aca1940559302031c025807f0f0601d403b87a9072a05741b183cb02d625341dc805500be012c02d80571306215448d80d500fa) (q (ReplayFast.packedGroup 6 0x2c4c3988c272e964a7209fcb0f01862c3458289b516161da426640c381862c4c0a98b0716124e6c4878909115a496c5828cf5027e2c020a9c0c3162607740a98b0483bb2c3c9e292991601054e3568b0f121e22b4c05945f15d504fe58797953016082c58140c3961e1cc40618b072dda2c12061c0c312361eec58284751611030e2918b0f184e5c94581409b8e3a1ce43ad92e306724c4203dc4f7074901ae0aa9143278e192a02cc2852ded0136393973f0a69007600e8699009a1adc9c080218e7e01ec00e8699094a008412782ef0a4a01641338081036e0cca02cc07b0ec20074b9586990042093c29291e10bc25e7c1fc840f00b204fc10440598bc214948f083f9081e408c2494021803a008417783db2499008634c804d003a01ec04d972b02a65a7c06188fd00425c2c831822700d61adcae7959f0c7214347eb94412c9215e416d931500b240141f68f3517c62cba035c66d17d5008600e972b0d32013435b81530a1a5a7c061809b11fa01ac3c9802080d71a6400e88fd094a013435b972b0136054c286969f01861d841fc81dd17d6048411386b705125a7cacf824700d605ac2b5406b8242089c144806b03664eec16d843b06c501ae090813700d62a74217840d0649091e0e694591539077634c876107f2007447e84a52f3e013435b972b00f6026c25c81530c721434b4f80c305220abc80b8fd7288215e4b72842b0656408477e81ad03663b847968beb2b3e0164802903306ea0fb43e387d31ded008635b80211932089c7eb94412dca10020a9c01d2d3e1a64b95804d0d6e1d8435a813f0d6a16f40b580231c0a12246d1844129bd04fe144815281871a6400e979f11fa5cac02686b70ec213dc58b813f0512030c35a8153891a0fe2061c6b7018504fe58b84ef027d026e00e969f0d325e7c47e972b009a1adc3b080bf013613bc27b8b17027f05ac0118e0501872284983409b80f6013435b801d03ba0aacb328699094a06d4061969f2e561d840a9807b009a1adc31c801d0d325cac3b0813f048e143404d86b507f1091e88e902481375cac09b86b70ec21434267958101361344224856282a71adc31c813f216e3fc4286958102a61ad426883f883bb1a6400e84a5036e013435b81dd1dce48420eec699003a12940db833305de0cac193804d0d6e01ec198972b242e26742159021017e1d8421481b52d3e0c0c148963f0b82109cab68247056e077409f8f68856f04fc8284247827e41c20eec575059607ec7f4407b8d320074252804d0d6e1cf4358807b2e32184423396972cbe5fd4bbf407b80f64eb4358873d003a1a64252804d0d6e1d840ee9395056e4d34123812104d65c3215bc04d00f64eb400e87610e7a178434c86b703ba4e5415b82bb051205aa15bc01d0ec21cf42f08699009a1adc03d93ad03ba4e5405f816a83bb1cf4a208fd703ba17842a9937883bb5b943eb407b8d621cf434c801d094a013435b876100f60774b8c861108ce5a5cb2f977e83bb077415b832d06561f5c38981b721b10adeb249533056d07761aa8c0280f71a6400e88fd009a1adcacf86b10e7a2ffc9a6401d803a461402686b700f6338a09fc6b7084901ee03d801d009a1adc0d787ad285d01ee00e899b009a1adc3b092911fae04fca2082870d320af4137807901fa063c0dc401d83ba01ec2d08b35003a01345a485a10ae22d0c2d086b711420b242d3867d0c46372499c8b2680f700740ee804d1782102c20e807b0a2e1adc4508c9518ce341c27b83b5083644645f7910e80f701ec00e441d881600745728bc1009a1adc28b88a0881700740ee8517166900760ee801d009a1adc6858ce288030b6c723406b883a01ac0dc4205af2a32a406941dd840a007402686b703ba338c2d18b2283bb15ec02686b700f62c5c2008b1e80f7013435b807b0b860772200c8a122664ce458a41dd809a1adc3b085a3018a4e6403d86f70d6a21d4aa1862d289a59040ee81d1037d081600e820516260134102857b0d6e100458288a1161d100616485a7160a13dc8b892d324b62afc6374205809a13dc24a801d0d6e1a6414887610802102c59e8adf076a0dfc2e0873f085a2c941b091d1071a435c8688c110a62434c86a82050b8e0a147fa84d3036a380a216c4bd0b5249d2205c04d09ee1adc2058ae50e5611e45a98221196a184c2129401165d102e899819712e253ca200cb691682149c31d4329a2fe18c2175c58308fa160200ec32905d600746338c5d009a1e0c35b8401188a168c67144018b564b4c637401d85d62b94194804d0d421a6417184010b56102c23c868109ee181c43e88bf093a601c28e80b105820aec13d91c50dde1ba400e440b809a1e0c35b8ce30b462c7a200cb35009a1e0c35b83b519c61eb468385a3163e13dc20d927e85d70bac194c5a1009a1e0c35b8ce285d70134350869905d62cd420085d50cfa188c38d85150652247c96888bf238a17acbad86bc865354441944401966e0bae02682eb11722c1a175c7310d421e0c35b87ad0ae24c44b5885ab263627dc5cb4081a3c236b202cc0591ff63fe42e28ffe809b0bac2ce919d010210b4026897f2e56552cb4e83650ba6275428d84010742102c5b484838ae218cc20d8903237230c2205c40b03430684319440b9a5e1a1c00b82150b7e5004be786d1296d1006a018cb50ae2) (ReplayFast.packedGroup 6 0x106c34384790a36184c39485d50eba2254447889325a221f499a925b121e4a4ca09865f0d2a5bc410a80b1030204849ae94d505be1c1c17b87cd23e2182c12786150e7630d2127d36f1a75091e04b8227040e00740138c7b009a274414889d304cd085e20d8729114e229445492d11126244c949853d062624d204bc027040e01341138c49012e179c2f1801d19661ca41e1876d121e20d4a3b848b1809025e103804d044e1ca404b8893121e085c00e94b91965085e342829e812f1ca400e8cb30d0a025c2f68869121e52e204bc01d19661a1428d87290a7a14d42ea831306161db4487827b1779009e103804d044e1ca412785e5004e242404b801d29ce32ca04bc0271212223c43b804d049e179c11382190bca00fc171820705221ca423c82a31682146ca098c1f048e14d424d80e70626117c10b87c30fa257ac05980972cd9085e00e8a4c804f2d041558227009a081c12782a524b65bc40c2818305c61ca42ea875d0a361f348b884790bce085c2f2803f05220abc013853508ba2254449887d121e504c15180e72bd629343e9885b0f6e100c26085f1086d0abe113804d05c6093c2f285e7040e0a9492d91710e5217543ae851b0f9a0aac23c87490b8a126c43e891105463502155c01d040d0a9600e87290baa324428d85e70bca32cc1de876d121e224c29a82e30eba146c3e6827b8e9232c2127cb23049e193413d4289821a04242c3424f849e081c11388bb05124a4c5a042a3877a24d2144c289053f00746594289877a1dca127c22705c6081c8d88289003a32cc1de824f07390a26343827b802e2d02127c39709d508f611e87ca840f013411387290baa1d741278b410a3609ec4f289e115463124344821b05c60eec13e8289040e4c4c14f82a504c604b410480b5025e1f4c18c8d59103620dc418818325a246c43e685ed29f610543db87cb068a08f2103c3bb05c6086c28d8729104e20d45e683150e9632c2096c27d07760b8c10d86890a361ca43e387b90fa6205c150812d05460a94413882510d220d45e691b1062a0e8ca7d8185067e08f42f68207082a1ec211ec5f304790a8e10480b4854309f41dd82e304361a243948d592382061405a42898c4e32c2104c3bb012a11fc104427b968201341138613046a32d45589401159908d63438234849f2c8c5a08687009a089c127828904f6005c49f851b0e5217543ae8313060e307c44787cd15a6185c39a8b5f15190a262ea96f11b8e468445288930512307a13dc24f044e013434380170836146c34384790e52175413d849f10f6224c60f853505130c2c5de874915a509ee0c08943128e106c34384790e521754058827b004e126c2b6887b10ee224c92d8c1f22e204ac18585a703722ef4397838f09c232d40e5824b1e9509ee04a8219072e1ca422e80e701661f4c3e787c70ffe0df40978247113220e418b82e7030d099e20d868708f21ca41e1876d0952244448792d110fa224c949849f2c1a091c10c809508ba039c963424f8d0e089c11ac21b002d01360268b2284430df40979198809b089c0268b410e5211e427b8220809b2d041278267049e09ec4f089e50a36089c394804d19661a14aa3939b290a08d4945876b121e086420c88b11126173429c80eb025e4ab2026c9e113ca146c394801d15461a2410d88f5009a22ec46188c50832105492d87bd112e20acbca85810a72196c23f812f025a173c2e680eb09fe4ab444488870f6e1f4417287cb2c560954150427b8a36089c133827b003a2a8c47a88bb25a223fc65887290baa1d744598fad16be301213dc2671966146c394939b290a243c44988ad0a720c443718cb084cf15c4658424f8a36089c394847912de26e42e28220848f146c20d8c1f02ca14d2113cbbb044e2e7c65a8bad0a3626e4309940117b1089e5dd857115c9083e00e80a08413146c13e82e32cee0e8a03bc18f166a077403b813705e25a6c9ea83b1079609ec129972b162e11e452d83351671077603b81dd04125b8c67f420980ee04dc7208b4080ef494c1048b3515be00745a08a5b15e22cf42d586fb05460b8448e8835107e01dc107420983ba2cec1ec88bc83bb007459b81dd0d6e0824105c7ad0141082659a8a5b058e2cf43118abb15be04dc178820908f2403c46f873f0bba078c91a867884135cac58b41dd966a1a843c186b7167a1eb43c28623123e22fca7e931b162d054e00e8ac0827f5cac58f40c38e3a1c7c38d8bb0814f1e8c450406b91422cd2010c06b1626030c5888b0f004229540538b0d088e04fc53988a1160904fe0618b1100d62c4c0108a55014e2c3456c8b0f15762c22053c06b16261cfc0618b110b82249a035cb0f1e7a2c2409f806b0d6e029c58185b1160e054c587895712a62c1438d87310a3620349a9888506da00920a9c0a7160604fc2d885ab160d04fe0538b0301862c4409f86a52e8e165c3098b09160e16ac2d1861e827f030c5888b0f0e62168c2d08b0516025ac458340a7961e1cc40538b070a262c12053cb05161e309c48e88ad0e624604c05837f15d616bc56c406b80d62c345878f3d232d01ae5878b0d027e17bc30d8b050e3a15c417c80a70b4e16ac1e589c1160e01ac2d7913d05f504fe5818b0f161a5d1c2cb8613160e16ac17c8b0481872c3c0618b0d0cfe2c14a7089b5121e24244569175027e))))) (q (q (q (ReplayFast.packedGroup 6 0x4374920823b04de3a347108e5100ce382a108c03f1b7e175c22b845508b211347408e7d1d1a39e40be80ff14ea0efc7308e211ca24764705420f90a21fc401f8dbf041e18146ce420f90be0104104c03f1b7e013c2ed85d9036206946aa8dd5012a043c3d84125807e36fc02785db0bb207240e98dd51af6043c122403f824a083c09281c31baa042401f8e7500ba175c104886d28a639e42a78e810a662abc1274209824a070c6ea8109007e39d402085db0bb2208c1278e810a9e39e40298e850f6a02540da8d54824b04946ce8ded007e39d42ec85d70baa05341048e890b92171c73e8e811d22153c73c8053089a0ecc436886b1046107c24a85e9113638d4746826313e908260928d9d007e39d402e85d50a96076c2ad8e811baa39e42998109029504966f6803f1cea175c1048e890a9607940ed855b1d0235ec6ea8e7908ae037404c83b310b60492104c16d022e37b401f8e75008201746a185d70b92171c73e8e811d0a11bc2a785510a8a39e425091f9113606dc029844d076639443108d5510d6082481e80e30f7100fe01f8e3504223a240e781e7048e37b2108c2111cfa099c2e28e8084cf09a41338dec84ef17247444267842239f401f8e350b92099a134c2111cfa17642eb81c3039637546bd92cd0a9e39e2133ce8903ce091e1f48e6e848b02643d8421188d23a14253842a807f00fc7428e91094e0a9a104c10102e6121c05692410411047613a8268807f091c6f68e7d007e172c740403f848e37b41448e511cfa05cc235803f1d1a09dc86e82111af603e46aa85d90a96153c7448e79275e1f9408e403f82e603ac132803f1c1609bc03c80f91aaa00ec122403f84ca00fc1224247851239441338e8108d60bd409c824704133a347cc826f1c42382c01f85d70baa0824122806710e5099e07e816f0512394473e805d08b60a4c92080791c42094413b826f00a23a347058267007e227c03880e104f50a4e22d85d90bae11b42308e8d1cf2099ca1f88cc851305540b896e484f7072c6bd426988d20404023424f88ae093a133c5d70baa1d34132845f0c5d093e2ec85d50a661082123c269027109162a78e7900a601741048453264108f607580e91cfa38d41348320841317642eb854f1cf2114c21a409f84aa096471a82f51d19017602e8ded02b636fc0b08d9d02ce39440b48e811a86118a02ec05d038636fc0ac81a51b390186263809e80bb37541048d9d02b236fc084806500c201742ed85d9039e072c7448d7b01321ed400d87dd100a25aa113c095044306c46aa4219834a375210bc7e30195083e6ce820983663a12103cce52201034e23b86a30d0221f444088bf0cba1274265829301a507761be81f907e9067e34f951c83371fb40088e24830b1c7c1e7837f165102e61e7827d076e521a057c19b033d025e069809711b901362b8929e804f009c02680af024202e2097c5030d5e1a4c65e928282431d9c27e828b051a063c28186af0d2616fc0b58243084e513417f815124f223ec8ae40b9804e2d0402680af0172060c28186af0d261ea494186d704ee0484892857116d1048609094a28173168c386944d0b7e090a057cb41004e492424a81850b4604bc0ee8ae90436146c3ae83c10172030445388a5040e20a48df837f148e31e405789ec817327f44fd8cdb0172315a103c3c10436175445388a525a220d48c6831b062a357429986ed060a31e20eed25312fe5b3c1c68c40825f007428d9249156229f456980c10ae2238492d812f151a494c54d4185968206149cd8b6a830b242492d97951665060e3cf86c6825f0dfc418888f11ee5cbc29a85e70dc504b63e688f7230104862df95568173086c34480b92d7d0136026802702421ea40508995004104863d6820e812f1d7423d87b2809b0134b6880271682013404b812114fa1eb42234097809a299c1da802716820134090851b249235cc4138893092a025c27987aa8243492424a8bdf159e488c5208a3f0d1202e4b5f8b60817310fc13e83b505c6146c2ea875d05860b1405788c11ac2106420a8837106204b441491b10f9a04bc60392e907460a8410481830fa6206c11e87b6815f0b14161843f0d120f941be94fb025a212420c9474812f01b442792c304ee09d4824912d21b6188c2f3853d06222b92026cb41004e02bc5b283b924921a143b68909024200743d591b1121e20d44498911117e0314148851b092a2ba41718221012e06040c181851e22013450c80b902563d343e981b90fee072c0a28fa882431a145aa8b32815f00745b54097ae620112026c69b0a7a0c6420985e7042a31d409084ef0d81009e1038027012e31842458097162e009c6308207009a089c60c82e10af60774681868708f2285439483c306e2466453b8911121e242448a887d106a496c3df8315256e0a2410a8219093e126c22e80e7015e33fc35c8cdf07f502be05882870d2a0af204bc097196a081c123899b050e007404b84790a3601343098227015e0bdc9ae8181032a5bc44538217266a337434a8245285a34fa057c2270e52025c28d841b009a081c123824f0a6a14f4143801d0d0e11e43ae82670c461d24057827b25a24cd49498695061635d469f4267840e00746a082270e52025c0268207048e093c8e18291148e099a13dc7290baa2444404893505c230ea127c287003a) (ReplayFast.packedGroup 6 0x2643ef880312c6586200cc0e108de3abc0aa81c31f8e15442a7816f015a44ac0e581cd1e9a442c07880711e9a026407f846f222a04ac00d806d01be032c00c87df08a61fac89683bf04e6436ca4f90488037445413a82f51dce490400d957321b644b483592fb06764ee200cc03d1e9a02641288053019a01843ef80190f8e058c86d827904d644b4410906a81c3070c7e3854f222a02b4895911f089e072c7a680e129224d1c03087dd22260ff43e89129036a3c440a4970e81ef06d478840f1815a44ac263854f222902b60e780ac81df0a442234033a1b609740199048815b03bc0b880f71efe152c892855b222a1144029900b02d203c40ed81e71f8e442c08483e9264a426408e80ad222653d4896814b1b4e18a41c840f78aba155474a8117094203ba078c0dd03ca3d32077c1e72b25035e22b8451222658cc88a40d5813a3c4426c9115009e043c0a287f901aa436c25e84d9222a043c0a287f910de0d6488981d12216035c501912d08a610c41fe958881af0f9403640d5877e0354896806d04c64fda04ec09d036a44a204ec0f1259603bc04e80d709b644ac80580f728aa03f62e3912481ef01b480584db22561374beb85c7224a4ad475a40f1a5963a54078409f9d2a03ac07480dd223e42647a6809f259603c615482b109a6571204fc0eb223e12ac8944033a1b63a5412b826104ca41ac84c8033225901c67bf806f836644a2034c1a92251019e1ae860280bb1adc608403f84e658d4aee401b84de04e2009c03f1b7e01a46ce810700de3a04b4287f500ba39d400d85d700ce12f40098e79013e58e46aa40678bb2176c01f8dbf00d236740838067009e1ed402e8e75003611a495c8d5501263a146bd84a72c3501be034801b01e201c407b8d7b00de017473a8ee529d903c6038805d1cea006cb0184a71d0901c60788e79007e36fc0348d9d0bb2175c25e8071087103de2ec85db007e36fc0348d9d020e019c027806f1aaa024c50d40f180ba39d400d96331d0903b680b8498813f00fc6df80691b3a041c033801b009e12f426c8d7b01b6024c076407190c21ff4474406f80360174a528e7480d301a40bc8531003501a600d805d1cea00fc6df8e811d0a58cc73c845100d206cc4308ded0ffa506c0384033abba00cc2ef401b8036019e01e803b00ce367200dce7d01e237b413b801b1d0a06b46ce806f1d0239f401f8dbf0a8e027a00dcdd5003602546aa803f1b7e39f402e8e751d0a12bc0db96311b3a027e04f8e78803703c46f6803f1b7e043c02785db0bb21ed400d87f5100a08040788ded007e36fc0878e7d0cae1bbc32c85c9030e062494392970b0103c602e8e7500de509c740409f8bb2175ca2e406f80de37b473e809f1b3a00fc6df80f1021e0862078ce7d00de37b404f8d9d01e206941138dd481e300fc6df804f0bb61764b4287f50f6a00ec11040ed8bb61764688409f8b8a3a2401f8dbf020e00f402785db0bb223a43fa87b51d0a06d46aa8093012a35ec0ef8dd480df172c73e40698bb2175c21a405d8bb2175402e80691d02115c127841f1b3a01bc0348e8100ba3a141278d9d007e36fc2eb81ad1baa043c076809f1cf103b6b42941528a5027e04f805d00d23a041278d9d0bb2175422b841f092a3a1401f8dbf035a37540878041009e176c3c393e51af6355404c87b50fba1e9a04fc05d00d23a041278d9d0bb2175422b841f092a3a140d98ded007e36fc0d68dd5021e175c25e80131cf21e1c6c88d7a80d301a473e846f013e0afc6f6409f80d239f4237809f26c2394204fc0691cfa01742ec85d5013e125420f84591d1a0fc4b308e34813f01a473e83f1013e38d2034c05d0bb2175422a841f01da367474284971aaa06d46f6803f1b7e17642eb80691cf217242a38e8881db01742ec85d502f250e47468459083e14c4037409f8bd23a42038c1ad1ba901be73e849700cf35540db8e8480bb219c42f8851103e1f6c3f8805d089601bc22b845508b23a0473e8e8d00ce367403880f501f635ec3d38d5480cf1fcc0334071807e36fc2ed85d702f20b741368e5119f63882033c03f1b7e276c01c833706060dc4b408e5080bb027c6f6885f0fe600fc6df80ed1d0203f46ce817900ba03a4075823d01e238d473e8e211baa040c11c8e5080bb03f46ce804110a203b4740803f1b7e013c02e807104a2019c71a826104b6394470583232401019e01f8dbf009e0174428804100e209440768e8101fa36740bc809f1bda217c3f9886b10460c8473e80671af603cc9518cf308e639e474686c9070a097c7448e211c16077c9998dd5066e0802033c0ed1d0203f46ce817910c61f4c42f886b008203dc73c806701f22ff46aa40f78bb2175c07b40fd90be1fcc01f88e91b7d03de261843281db027c6f688510fe200fc6df80ed1b3a041c299968281e3038c0d58d5481db217c04f8ded01da37540d68e8481db1fcc01f941b1b7d027e42f8041041e027c74085330412367204fc867103e084443187d310a2217c020803f1b7e013c02e85db0bb24e1473e80ed01b203f407880f700e238d46bd8d55013e098412d95b9012638847288e0b05221ec41a181071b3903b69c28e7d02fa219c40f821110be21ac02080671cf21b240928e8880cf2144433803f1b7e013c02e85d70baa1194679825100e203840768d7b1c6a)) (q (ReplayFast.packedGroup 6 0x213212ec3cf0041095e00e8a5e849f3d041f18f42808b11e428d8723008a1db40c08911121e21f4449849d18b214e2126c5bb03221de2123cf85228214cc8aa40a9815207b2122c3b90e321d7c32391b729650896179969f044a0cb41358708847b1a8c56e423986de0fb48ed422d834a089a115d1db1fee0f8c1f4907a844f0bc446c422196c22acc54a8197150d03b628180ec84330e4cb9187a88287043c0a1405b80b63fba109c5710e3a1cc42d580ad0a364c4416f888506de0cbc447973a8413009c69741f38bf628d20bdd18b1929045608a8a8282eb31ac2d48c5682b34b9483c41498e6216ac28d85130ae24c4438e8885101a00941f3814882775a744ca41058f5a006207ec3b129aa199c11c40d5865a09e438440af81aa0bc401b80af227e0eac925407980f20b7476040e782b2082206ac0af05e200dc36f943914960cba057c0af05e2086406a817901ce06b41d896052fbd039e06a803705e204dc3b3840724f5035601b926d015e0bc410c813701aa0d4438481ad01f9035605782f127ae0bc4082832c815f0bc4199818f055a06e2044c77b1f6d02161f09006806f278c01b408385e204dc19688ed042606540b540378b6e5dd4041812701063634146828b02d619dc09d80372a7e0bc41968287026e1ea49cc8089010a08aa044c50f01ce368a041c137049a020cb7286670cde0e4c13c86d905e209c419996c1242e0a2c14687a902764e6401b850f0856368a041c2f1026e022404182210b6e19dc146828b049a05740b58743029a02bc1d487092fbe4bc4b2d822702ee05ec06a8da30822395c2ac81ec815f0534178813702ba1d0c146828b02d609341438677010602bc1168d8d065a05d410881f2845b05343a186770106022409b817b28c24aa40f9d2f12cb6368c208855903e50886041808b04420bc43b386c50d9e089c0bb820f02e20ccc11e85ff26664f6c1d5822c847b0224143828b045508e63b38295051a00da116d3170ac5089e09e8d8c84430bc45178569065d086613a88b6824f0bc419694e3024e07447cf826f2879049e2db828b05e2538c19693871b1216dc146828b006e063ca12867705e204dc3b3812703ce0734927848f03c605ac2a884112a16492c25385a4824f0bc419681271b1a3e7c0d9881c84230404a92420f870e0e2403c4209809e00f46db416f9f020c4c8254149999a0db20a2c38d21f504e699c8ba6825355c4116412787aa4cca092c1772e2d0476349846b08e612c208cc693096900a63b1802881031a54040411787da006207fc6dd175d03f63a381e281ef0b5409340f59d760062047c58b011d03c625f8a9081cf140c5f740e18e363eb206fc0e900d9005e343801681b31adc38840d782fe481a061c0c30a3900c64cd803081ab0ea409440cf82ee55aa056c75d25c5027e0dc858f0381023669880271a3901c67c5830f21f501be7cb829d1dd901a65f9844480c316ac37040338e021c2c2b2401b8f521cfcbc0401980660064030900a803300cc06c806900323ea400d8f7f02b2202c89494f5035206d47e38f1101ce036c88f8f4d08d201ba019c069224a00647d4801b1efe041c0198f4d00e2447c9929129035206d47e38f112d0a1fd43fc87d10fc247b4278961880e301c42778069224a006c7bf94f50a6644a4253927e806701a4892808d2256171488f80f50b8e402c00c8fa900363dfc0838159007a013cb4287f50ff21fa404f91f7006653d4099403388d200ca04fc069224a00647d4801b1efe041c0ac856f02650236034808d03a64c92019c251006605ec03c408d81ea136c034801b1efe00647d49129101653d425394e880e300647d4801b10163dfa034c06900323ea400d8f7f00e2022c046846508e6445489488e9225a447c00c8fa900363dfc0ac803d0fea1fe43f4809f019e436c1fb8038813f03ac07380f7201501c615f8070813b113c3c04071a016006c7bf8069223e00647d4810702b200f40a2834d0ff20c0c2e4912b0a8e445408f837b2ead01a600c8fa9003611bc0348fc700e2027c0fb81b923ae12ac25e809d1b223d3204fc46f057e402a038c06900364e140de406980d2402c03880ad013e3c42056c49500323ea400d8f7f020e05640a287f910de1fd43e880e3003e02d47a680912252129c8898e57097a13641ac911480e301c489481910b49027e0d7912880e34c6c00c8fa900363dfc083815908de15e40be81450fe60d340bf90db2016581c277803d009e560493f877f035e3c440718f9f06f659843dc8459225901be25380d50a1d006e037900b003601c47e3912900323ea4892815b009e06dc788803b01c6025499280d72836523c3fa87f90af61f448fb853f2bda094424a82910586169484c82d71406552c89692c30e2901c60d69128803744a480580191f5206b47e3810f0036151c88a856d0b4e056ca0d87f50ff206dc3e8880110de3c4404a853f2bda523c0c384950d1e09f4ba8911306b2514c4d086a71169006e805801b22550066056912b0032402c07e81730032402c056912b0b9214c488f406181c6027c788401b8b92171c88f8a2f2249006600c91250036447c05685c52255006e00c9125015a03fc0e18fc72252072c0d98f7f00c2059408481330fd603dc056912b0396006c7a64061a9ea046423484a725c2143cb1894ba8037) (q (ReplayFast.packedGroup 6 0x9e1b7871d021a5cac2d1851b0eba2eb4a58802724b6160432b87cd05be4432013c71d111e22bc12b9337082613bcb738bec804b1c742b8851b26220f2439885ab015a1fbc442802502ce223c47b84ef01d6095cba68539253a104c22a810b0262099493c87ed132247da00bc013052a5cac08680308027005c013804b0026252c010919d0ebe09f41db8019014e32546838b6101064a346604083803a010a009d19d0ec2020c13e83b70026146437586f30a420d941e98c1b02f602e4423872d120a21a494792331246184c9229401183a3432041cc67187e318c6358ccf12064d8c2958c4c8027467413e83b70026020c1b283d3183605ec05c8727120a2fc4610887926c65e4460e4083a33a2d248ce8b19233a2d3403dc71d0ae21d1c3988ccf079e01ec48e8893115a08e4264407ba33a49143c485a7168a1acc593404b802e0a54013804b233a139c9298743169a2bcc039d80b2896522a025c01d233a252c053826c804f009c018d19d15c1009e8ce810d1691005e0139253002d009e02580170062009c2568b68806309746664027802e012c013813f0f46359a013d19d00e9005e025868f004e02ac018894b002e04fc03d8b0b00e6065c616407b8ae2252c8ce807b014e500c48193391989005e01380310096035439f808315ea085400b40d5804e00c4178813700961cfc04181e3042a060400b96f1114a22b4c058b528063012c013813901560354383815300622da42b880fd0ac22bd207ed4030e3a146cc0591b911f2104c20d92351a4a3324b7896c51b46060407e8d2a82a7012c0138139029318ec5b440d58096009c09c80ab0a361d7481d81490e4e005c10a808301aa120c63c8c390e760ba48da92e8810704dc17884f902ba020c0f141499a5e139c31940d586f234e2055c04b004e04e405580d51296467409f88a1272104fe5b084f7003a0b1c2e0804305aa143484790b5076e16a462940d58a36467409f8c7918724ba442588a925ae169c0ac97c52802490c389933301a904fe2b8940303420e82055c13705e2094c055921b030206b4b788dc1114a0854456801712da34ba055c13705e21cf40f180ab026e3904358801d075209a2055c2f1026e471cb5094ad2f8255c49ea8777032602aa09ccccd1382026e1e59774804f012c013809b046a51ac57a409b804e012c57285ab199a15c404d935316ed009e013804b233a04fc4bf8ae50ae2029ca0181390ae2500c39f93391af22e8a09fc13f04620f043d18018827f04345b080278096007435b84f7058e009c0398ae50782010c28682d5211d009e16386b7003a009c14f8af507820dc416a907b1a6a423a04bcae500e713dc8ce91af014e1352025c04b054201cc04b8213163d025e09b801d027e32c46228e41076e2d84009931f0d06010c04b413f826e467409f8c49014e390499c8c43226630f209fc3b7003246740538b2280e74674572898d131e2e0c2b8863d00e62e7c03ac0a71acd01ce28d85ab079e1cc40a49311004a2034689815707020e0c27d84d680970a840258ae5131a263c7078b9f02a60522025c2a500962c8c02dc213027d012e1788137003a1cfc72085dd00ea078c0ae82d50cc20f5c1168195035a020c0b58d8d0446585c1c98c1100da1e54025805b0b8e01ca152c2f1026e0074bfe84a52436529ca5686910f2a0f5c11682d50cc24e245c690ba854716ac33d42a1821a2c7a04bcc45190209f404b429f804e2f4214ad19d16910a4e8c9872c851313ec31286ba850f042497b813284730dbc8c04085ad920fa4042422ba3b608ac11c83e707e2422213dc16102ca404a13ccae3021a41d213bc10d16c109ce89a91390b8e4062126c38d21f60cf48b2422f8796498c0aa91f92eea1b720cfc3cb205a49ac1f396e521f5054e3c186b70f5a03ba096d51305aa41d4861410d821a054c0968961014e01da096c12d0041054e086824d021a0c0c096815306fe1e6c00e80430b82359c164826d071a31442d490fc82a71674086412d821a054c09686b109d2067c1639785079650a20cfc39717da4072096c37f02a60434148804305c61d7c38f873f0b82249c8ce812d058e1a0c0cf8b2b167244cc5a2412d96b22cec5a385d70e66146c0964153821a08bc0cb802d02a600748ce8a59226629720a9c10d003a054a117c01d14b5054e2e0951314c1043638f82310e6200741bf815305c614bc1da82fd045e0f3ca8f86f51062214c47b831707e653c408680e904c65a0c3f685c7105a535c1668aab14bd054e118837f233a0c0c01080772622054a12bc571178d08c68ce830302a6009c5ab419f8e66067a0a9c1530042007452e8b4304ae01dc139925304360f042ea80c30eb60e342218c2120821ce417093bf0462230429693c721a509ce1e0837f0e62460447c883306e6494c5794257a4a60e34221825704e6007413b87950f2e4c6c03b826d0d22541c00c90e50782297c20d8a9e84ef007445e874484e7155c5a04257830a155c03b418587b2063cb6583ad0cde1c1c92841539692054c5a1843f0c261f0410d868905225afc17e82c1169a356c3a2415384ae054c139801d158a24e449b84e50c460612139c273003a1d12139c01d0f464d1459a81971505045608a8a9284db0b54334806c833f186c0cf42698e8613e4294808284cf0acc03b4261879e) (ReplayFast.packedGroup 6 0x26b4b678b8121f639a47e287352cea4fb41a58349017a1f34309856d28e204441a682590afa46247bc91e303aa07a40db81fb00050a561e1829484db383c14640a1851a0a5cb4e828d052e5b8c110829702ea0a341e292532eea16dc09396c1006e12141368299014100de01b8284853316ac10988d715650a5e1e1828d132a0a561e28a508333294c1e88a6682eb0a341698199051e1634927406180c205d2149d3a120590a361dc802084970f44929815c837b06e425581bc819b024c12580cd07824f32122d32f1ad9044e1bb86ff0e6a1c641dc83cd05d24cfc9fe8245107a21546ef834907ea0fcc089968503f60954baf427984f22cd2142d13f05b20d9a118c21b046107663918b16833b1cfc2dd87630516010c51385fd231e589c142819d03b20e6a143c2e12eb909361108018846308c4262422f9f6a067e0aa915f033e073c0e181cd03961e747e791371eb602641178f8b02ca0a1c2b8828d04320c0c126428d872e0f3c79d4287839a073c3ce81552d660a1a0cfc155029a542c0f3819f226d086608492f72e9d002600482188037002400d408d8012023204fc009013d060e0048182851700243fd40d980120362024c009009109f6004890a84f300243874277801214ea134c0091c45099e004959484cb002475d42618012252212bc0090b1d094e0049354847b0024aaa423980125c8a11ac009186d08c6004932c845b0024985422380124c22110c0090f51086e00487ae842b00243d5420980122d2a102c00915cd07ce0048baa83c7002456841a3801233620d0c00918ed065e0048d18832b002463441938012343a0bdc0091a05059e0048b3e82bb002457e415780122d9a0a9c0091a8104fe0048b30827300245b5412d801234ea090c00916c504560048cdc821b002469f410b8012250207ec009198503de0048d1c81eb002468a40f180122f12075c00914f503560048bd6817300242d240ad80122c82055c00914c9029e0048ac281370024684409780122f3a047c00919dd020e0048cfc80f7002467b407780122ee203ac009156d01ce0048c5e80d703949634069ab8a06e202dc0090eca0fe402481a305a60a3415c828b011e5c4c287404d801216ecb91404b8012515a01acae515be00840cb8ad6806300249f1402784822ea2012c00900d1007600480f4802f005c00e8f03052e3bea00ec29d053640e200bd04521120a64787401380121eac07b4009804a005c009873f001200748ce85c1030a249c5b080750441009600b80130012007455a8ab3021a252c537401780120074013810d156a009c08680170b46002400e919d1582004c02185c1025a16a45564017804e043400b86b70026002400e80430b820b240128031155a09e43408204804f005c0098009003a46745388a6f004e025c5354027803a002400b8a6f233a29c400985672266010c53640178d6e005c01380318026002400e919d00d62b02013c01d0012296c009801d0086005cb9586b7001200943408027155a41d410240278026005c8ce80a6804b004c004801d233a211200bc01311fa197ca1a4013802e0e5c0188013001200743b083cf0c6222a401280272e562c5c07897ed0a321482013c009004a009c00e8ab4804f00740868a6e804b00c40098017079e18c445485ab0012007428d8ccd196e160448d865b2322486402d8ae514d61a5c2d18024802f00c40098009003a005c54b810d14d2084c5484017a4a6004c0188267009600d4004801d004e1a5c2d19521002e18c4454979502422ab40868a6c809733349298016806b002400e972b04262a8404d8ccc8063004c004801d233a2b040868a71166a00c454984e724a61d0c0398a82806300748ce8ac1021a29c459a972b153e0e5c03d8114804f29fca358a6a802f002400e80348027002400e8a66801300240098b41233a002403b8b3d004204342ce8083076e007400b82c705aa009cb958ade804f2c5c28684f7211d005e8ce8b35002e32e4b9585a9162e143427885c12235004e004801315be043459e401784ee2ed2009c009233a2cd403b972b162e008413e83b7079e351465b86f3052500260098009002e009c3d1931a804f5cac57283c10b4600745b082c72e85005e009972b00122b9400b802716d217bc39583c10a3616ac151826125020b9c172891f123a246c46591bf246a07cc1754027802e004cb95800915ca168c1e0820928d60074018872f00963354013931b0f5a0134823821b24a630a2026d5752a124b62013c209003a009c12e8cb6804f247c48d92d1246a5e54013404bae562b942a6925319aa2c2a018d72b04122d6cb958ae50e56146c00e85ab28d602b4289888505c622ec013931b0f5a04849298c08804f314cbc889788013004cb9585a3002e1a5c0868025053e00740218013002e1a5c2d1972b021a009400487330e6a1674013913316e25e4c5d2402796f65e4c5e940098e3a04342d1851b0d2e002447f88f9120222fc91a88910f7a5e5412b8413004e00c42c08c7f266d00c6b95801d0b4e010c0868ba32a262e9c11e9700804f5cac14f4009ae56460494e8009004e043400e829f0062010c3aa40318b4e04343a08b5f124e2b1a004d29d0c26460438e8571021a5cac2d19133009a348420984ef053e5b9c004830917da2dea013d1812e56009c0868083053d)))) (q (q (ReplayFast.packedGroup 6 0x63c94d802b050a0eba015c18f050602e424a9775071a1d9c28584ab0a06128c01581f101da14da015d775071a063c2d3802b007e08d42218755000648da01fcfc520023c3407180950a7e1f4c3e787f70fb6506c0658fa503ca3d22015d775071a00a43b38b4d16d25b3c29b802b1a7a04e45a0814726b100ee1c68027252900a639f83d925b5005e1c68235011a092c87040158d5e141c271924a80134e14bc381ff005200249318bfb06de05f4bba824d002a1b7c11d82752dca18d42d782ef249a08cc001803b047a005c025403b8102031405f8244802f005c10981931116026a00bc07b1116023a00ac24d00125dd41b7856d03ee005c2d782ef249a08cc01d8003007e065c0a98015034100fe01f817b01ee1c7489985f9022a5004096403f8d4200fc59a81950e3a0f3c7c3403fa62216ac4fb808e807709345b080030106043410980f4802b0f3c00a40298012086c11086ad2851002600b800907b60932004c17d0052094c9e38008805305f40ff81d52f0e074400b8387041e0b3c679846f1f06000c09f4017a78e4eea00ac5ab28f5003e00182230119001e0b8826b02450016007822b071a08ac00a8337000e0fa41f1800f02e2583c84b94cf20b63c04071803b000a0e541388fd50406005cb6f808502d2171c8ee90a10ab6423200bc00707c60fa4780800f04560054a6781712c1e425c82d8259066e0e541388fd50406039c1f483e320b6038c1278093042e08da00ac00f000e0f8c1f48f011f3a056c071803b07c600641f4822b002a4244b259201071a006c84b827104d60cdc2a38fd520b6559c846401587c600641f4856d0b9622ac8479093002e3f04014909708be0052014c6cf0435005e1f483e303be06b41278f6f289e14cc84584a704ad00560ad804f01c600ec1f483e3012a00543ea8e9f23ee018c81b8259052255d482d40158ff2201410083cd2355003e00383e30032086c110813707d238e4780822b03f2003c04288ab0b961e3c84790930d9e425c22f801502ee0c8c18f81ad1faa0f7c7e0825f0b1602e424a836909ae09ac028905a802b001c1f183e9060606e47b781db069a3e72007c1f9000e0f8c00c821b04421ab41f48f0101c608ac0078a4b211e425c36d85c908ba1a4c850854701ae423484582d1206e0c8c04f400780ea00541f78019000e08ac10d838d12ca088200ac06d043601d4003822b00da005484d86c5071a2fb41104015a11201b4277801504364f4c9e196cb04c90056b258016800f01d4115800700da005410d86cf2136292c00bc5cb21390056003908900da005410d93c32a0201b410d822100521a4c7f6948d01710056003806d04361b14a148220801f15a41154007860601d411583ef01d23c3c00c80071f4e003c00a8017208a00fc18f8f7b0da6066c01c403f9ce604dc01f80ab220a116c22791070a86440a01fc33302ee112c03c910908a61164881944d2201005618183231ef600e43f387f3255e3dea007c15b009e0fbc00c8f0f1ce603a409b8303002a0c8c18e800f1ef6098c16182550072442483387ed00ce1f5410d83df01761b3c24a967f235100567878017208a096c035400780ea0fbc00c8f0f1ce603a409b822b019e00fc00b8053000e3dec18f80a7220e05a400a806a814f0c7c09b8a28800f03a41818161000e01aa029c17100a60bbc18f94f9037244240c6845308b20d3c88184052201014e22581711ce604dc1998053220a02ac03c91091452029a029c45b089e441c2a79102807f08ac03a83ef0032033c09b827106460c74029800f089600fc02380ab2a6e039e0eb81b8801f0fbc1918f7b02c23c3c074800f052201aa067c17104c60954884906706b653e201fc2710896011c01f80ab84361b3cb039109014f117c883403fa20a117422a9109007e4402007c3ef001d014e739801580a6123c881400f81d20c0c1918f7b01ce3e9c0b082711e1e00ec09b93b313ea47d43e388170fda1f4c098800f002a02d424a80a7220e081c01f96312212440ca6891e520cd029e24a81711ce614c4b0b91a908120d7a035c03b060601ac3e292c5002220547bd821d0646411203ad003045601d41c680a724a60992053c22b00ea000c005812900420ed41024075860602ac7b38fe32032086c77a80e50536403411581b900ea1a5400580a70726033c0738f9303ae286479940cf866e0c0c12a8fdb06b6105c7c940a786063f8c77a80e5201a0e240b893e91f263f6c12a80e680eb06e477a80e50536000c0f18111014e05fc809857100e9029e08581e30302406410d86ad019e0e4c211916b0b22169c0538a8500e9033e1818f67201a094407392c51f2609ec2a5801a81573f8c77a829b000608ac06780aa8223088480c40bd80060062050c16f003100deac584a7005e02e2001c3c30142000c56d828d078a0f0c0ba80a104da000cb4e8a6b153e2a845518213162d000e1368221014205d41468003006e02f409393d4806f0f140ba8111051a000c13680372ee9082e38c8a62806f0dbc1e582950442379c92985b704165b0401b4295969a2b0438c873119e2491ca248aa723062af2088c28d2d3a000a05ecd8d01720694149400384da088414a83c302ea2b841e18ae50e324cf4484891110fa46ec23c9175121e22b441f828d0eb2063c929929b26ba0e341e582df196e) (q (ReplayFast.packedGroup 6 0x13dc8ab805d0a6200ea067c191231e026c09f80bb079e1d7c01886bf0b5a496448f85ad233e13d401083011d86034a066c51b0b560ca2065c6530cb60b8c1da83cf293a0e72061c09b02cd02b6033825c813700c400180a680a355447e6404d83ee06f4916403b804213dc117915702820c04b2785bf0136542a019c0b921d50086056802101862c8a010cb1700061c8c3b7890f115a0084c058b1e804300840018b170e4600643b7890924b601ec0168bed17ee5e545fc402181b22c5401d802100061a8c065857b00662c5c391889d243e243c48488352362013457693c1291a014456d40cb83b2482c484925b162e5e5458c40c3815a1e0c01f40b784ee16242d4811480370f7436e801a81271b741ee8272810706dc9e3838b049a463ca5780492c2e0faa01bc22100e500ce94c801901b255b400c40318b8200c416440198b760062017c26702ad006603d945f030a00640c88033005e302c024802708e23fd2017c19100f6517c605838c803306448cd8191051e020c00c8713036600bc01b8048805f1c140d980830e2600bc01bc3db11b100be03d87990106064401981b5006d00660418191005e00cc03d87630b3612440da81b300321e640118049006f0f6c1c6802721ae434c7ba8f0b006e098403e90cf2012073483d81d10a663e8c7b28d331a01006638387410f22236400c408380f654ea019c07b0066020c2d9953b0e7e4f1cb03823907b25e940ce80c1087a585c645978f28b6012401390df21ae3d1c867820d21a258740da8f08806716cc29186772d19002e0dc800b00fd006e0f780330012030c00d92631f5643840d9824d23923e02019c5630066030c0fa801b24c644e489a8fc91f56057c2e2804f1b8644c43fa87f90f0e136404987d1092a12aca9684a302b23c4c05a8573012a01b48fa80e5058602da061c0c3044244da061c01b24c5006602480188183064405c40bf9f2a3edc2e38fb2817b0884a8540bb80ce0082029c00328464f42028c00323624a1c13f82810caa193499f88df10aa20f417483cd06e246940ee828728ee41641f980e90212096c0c48803100e2014408882f043e0b34144948f23ee01441a3403b8d6e014a009c6b70025005600a803a801f003c01d40af815e00ea05ac0ed007502ae08c803a808f011c01d40a78d6e0412050ca270075027e834803a81371adc67040938d6e137a047d58300750236a5a803a810f090c01d4085a2ba00ea041c55f0075020635b8fd680fb1b3c01d407b8d5a00ea03cc50b007501de281803a80eb142401d40738dae00ea035c6df0075019e707803f00b5018e013814480b7016c92989e302ba018c102838d001e0dc411090fa80c75e3402d89e324a605740ab837702720824988816680b7016c94d823124a6016c94d80530076000c0338a670332018c52940678076086c0774063841659e202dc18f0076016c350805307aa0f2c10a8019017a0574009955902764d7448f8921015a1c4c45f87bd09ee601c1f780632a56469c09f4063841216ac2e8405b80a604e410a80bc80a7086c668404788de0472000c001051500ee01d8b3a807f000c126403b808e2d1c01d803f024201f45b2403b8242000c9fd890924b60a2c01d8047824200fc023804d15f2044c5b04047807e2d94090872300061dbc4849175079e5f942cb8b2c807f0484001803f020a2584010403f820a0484391876f1212496c145803b968e146c0608b2c805700ac00c403982ca14cc09987e710d6052c22b8a8a805700ac0d69136805700a401d901907da438413a802b06063e0489b81af1e26038c01f8087008e3eac01c87ed0faa012c7a781df04e6040ca4a404b8126526c0594047a032076c89c85c9226211bc139403f805200ec80c83ed21c209d401f8fab03b6011c89c8101292500fe01d9019226e06bc78980e31f0205841f690e100560c0c014810700721fb43ea803f1e9e024c066801f016613c414896b5042244c2015c04b034a00aa025d01907da4384092802a807f077c079823b04e500ae015804b000601241da8195030200fc039404b80560604024800301e201dc01fcd1324c6060a01dc1a9226d00ae7c08029000655c4015803b21c20fb41879019034e00fca8b8234807f00a400196632d6a03aa01dc029005655c40018275007608a405080eb2d6a03e4954403b86de545c259402b858236349cb8d29269202ba014c06d00563c4c14d80290a22406400491350076072c0e28fab1f92057c4aa92b31b8500ee50c8f4e8057144480c81b5226d00a637c90e0801f003c4f18220802f000ca0f400f831e0e5c007801703aa07440da81cd0366089c147838d004e3f147a48f0d1f4a0e9c06d810f030e20143ea82b50171005e0578027015e0e34800818f1f8a003c1cb8017005243f200bc0af071a40040c787670b4e00ec2e390ef21ee28bc2378017095655f47cf814f0d5e1b3430e402983d2079c7a48fa50132043c09a8186802f0e341cb8fc520023c347bc809501c604240c388050faa02d424a80b9002e16d487e85c721ee581c1344017a1de16d401d400f831e003c38383ac801f00a4bba929b031e00ac0fb81ff075e0d041d6824d0cce19bc33b82850e2613bca9f805b0172030c097800f0ba222c43dd8017096e482201dd0fd0b924002015d775005600fcb03803a807f) (ReplayFast.packedGroup 6 0x943fa90190fa207a47de9628803f043c051401b8002006c00b8005001a088400f85b50172093401b85cb005612ac25789b7048e202a015c1b903c20f8c0154037892a3e241a688e906060c3c3fa90f70fa20e34929801d052203149fa8f1c803f000400d8017000a00341108f6b0b6a202c47480b92a721fd424a84a7095e1f448b79027003e47b479b81df1f7d006e0008005001a088400d8f6b020e0d3447483030fea5e1c3f49001120e093200dc0010a821524110801b022e00da00dca4b02fe006a01bc001002e16d405c8495000a050411093ef0a8e00347bc90e711d21fd43e8803b011600f487791d71e1a00dc00f8fc503be3d2201ec8e90ff202747a481e921c20f8c4c9403b91d21fe443787f5104600f49038579113614c4872844b21fe43bc1ff9453023e186420f4017800200ec00b800504423e2c1a683032f0e01c4126403b8002005c002800d044249b47c5880b069a23a4b4883030fea4ae403187d10376494c0ef801d1f7a3d6c14888191e4100d6110902c802f00040068221205a000400b824d04424e82018c0c70091005e00b94390a82152400081790442006e298800b003601aca6685e12dc9005e0008031049a005c002800d044249b495c80fb052605dc49682ed006a0374ae28f5a806b056c02780351f9a451482a9163021e010412f845923c500d60ad804f1f9e451c82b91672836115c18687f8806300c400bc00104420784a82824c800b00041108017000a076c7b081ad1f6900160008017044200147b08035036e3ed201ac001002e08840028f61001a3e540058fb5049a00a402b802d00ea01e41f7811700da0dac7d24029945e2494a1c85b50172008e04780aa800b008c01480010442003412681b902da079c0aa83e3000a045cb7290e080470004014800b044200340f39019006209340aa800f004500c600681be80530004110800d03ca079c01880291ed606dc01a4029801a07940f38031005200d60008221033d00a6000822103ce06dc01a8f80802f00a401d8001044207940068f3703ce005c0aa814d07d20f9c03696e51e9100ee000822100523ca40f48fab001a00d47ca4037812a04243e887e9100257b44a2818705220c0c1cb801c805300040068221005207840ed8f951f5600d61f1824c80530004014824c8063152c0f5402d8b6a02e2014c0010256003411081b90052079c7ca8f8f27de02641f68fa507de01b4016974f04321fb41cb83b710260ab41ee8f9706aa57d47cd402d86260ab47cb4029800204ac00681b9019208840f580291f7e0f8c7e44029800204ac0068221005e40641f690e1005a00a2017c399017500b60b896e524fa0d4c1568332801b000411081ff03aa074c0e481cf006206cc0da824d005a3eac7948f611f1e3bb404c83990212036c9a1800d00da200c40287eb0faa3714059804b1f4a09c4037402d800200c412681b5036607240e981d5044200b47938f811ec63bac1cc810f01b6003440287e12b6d00b60008031049a06d40e781c903a607541108035002e3cac016802e806b16d40008031049a06d40fe8221069a23a4181830f06261fd43e880b9092a007c019ceff26ae3c32018c00103a607541108f5b226e000411081cf1f6a000411081c91f9e093404c8931100620143fb87e11b8601946fe402f9e563ca47ab83a7126200244018f490fee050a016c3a7004b24c40af88030fee370a011c003004900868cd81b3047e16bc46c40198002226c6458036802f00041108f4e8003002c03d8bed0002002c03d92ed005d000600b85bd0e7e002c3b18031014201ec1b08001003208941cf816b1b46008a00cc00b0032000c00b933900020d5c48a87bf121e22b441a891110fa008434580b900760d8401680432c4e0f2c0338643006a09041c681dd00a651dc0fb85c90b8e07ec019960d008a4fb403e8a0b014a43e2021c003002e16f40058019000202e4893403b8016006459a800327f6243c4568017005a602c5a440318086005e7078017001601ec5f683c6802f002c00c807b17da005c3398b34802f002c03d942907962fb42e0873f00621c6423d85a90076005c484925b254245e428c96fd17d100ee00580310226002c03d8bed00621c642d4847b0fb2146c57840318016006403d803117da2d2423d85a900763054391851b0fb100ee0058019169221fc59e4031801600646338c5d0b524be4454891300064fea00dc6630cd601ca009c0770171002e04d800b006204e2005c0c301760f3c067809b0016088c9c6891b246a004cbca82088027088c1e780fd019a032c0f982130345002e018809b002600ec34d80c50902002c00d84b480170174005401b8b7e02ec018805f0016029c1da81a90076031434d91d1072e026c2538675040a0164a26816b283214840e5801a801700ec062869b0902002c25a80cf01760f3c1cb80310d7e030c04d80a7076a16fca4a924b07ba11ac3a381550102579c0dc40818b7e47440c0818b1a260e6c02c80f08017033c05d83cf0186026c00581811a260822005c05f0076129c2808505018a02ec1cb80310d7e002c0de8f9f01024974920826f118e16fc6d1842f02a2046c814801a80bf00ec24080c510ea4e3c02e80310d7e16fca8589250381017627780cf01760f3c350809b03ee017c104403b819e00c435f80210172))) (q (ReplayFast.packedGroup 5 0x400480050442002cbd2800d05f6003c0a4400d83224894336866523e61d94b03809f003207f4008400980020014110800b0012581c006876523e60644bd29225013e09a4332866d011e006417a8011829a02a2006c00124410026000803f0b5a002c11197a505f6003c13e4007800e00340048001006900260008009001a088400b8f210002001411081a703620934018806722ca00441da8060802f00041818009001a088479081b10023006c7da4009801a001400881cd0396070c00b8303001200040e6977503860934944801c801300041108f231fa244e47ae81b101323e3412683990432058c0b290fd0012458200bc001001a001411091650022003400081c30442055419e8144802300040068005044249ec973950a801b000400380050442002c00681b5035e06dc8178fbf1ed6093408480111f2a005c057802702e20074041924b20564f9495c80fb05da407c80d80392061007600081550039009e000824d000a0faca32801d800602da00bc001000a08840da81af20224004a578026802300140a0806903d9003600082211df207f40d481b3049a3bbc775800d1dda0d34181830f062600ca006c1cd005e3c4a003c001000a08840fb8017003a00340038f231dda269c2e481730a623c6a003c001000a088401585c9000e12ac0148fb0800f00042e4824d035e07dc00282210016001c9258fb101060554001800f016d001e00085c7049a06bc0fb80050442475c9f280fb2f8611bc05f80511f1202e42bd838b00920c0c11f83eb128a472c1998007242e1f9c0488011265e417c83b9195066e525a015c001035e00141108fb71f1a3f4408480290056475c9f292b901f65f0c237914f229245a401c91608057000411081af03ee492c04180b8805300040d782210016013406281730af259540464025804e43f200ec001000a07dc110950b24f611bcaa98fb4802f00041108017003a06b40d58f20803b00041108005002e09340c8818f003a06bc7918eeb10b2018200ec00103ee0014110927b2a160704237957d018a0074181801b869a3e2a00bc14103ee00140f6800103ee0014110801700d2003493d94ed2a15005e0fb800500d200040fb822100160034a8580472bcd00360fb81b71e46269c2e48a2f1e3500160008221001600340028017003606b40db8029049a009477c8d6b1e3a45bc777802d00ea128c2538079021e3c5c02084570056468c05a80de8057056c02791e304a20fb403f8f0c804b000400b801b049a002c11081b70052001400681b7035a002c012801f255600b403a807907da0fbc7e2836b00d900968158fbf02be00b404a8dc3092a) (q (ReplayFast.packedGroup 4 0x38404b4015800e1e940ab4011801e004c00e8007002216ac02d82788027001400f801d0b7e005c00585bf002a0074010813d0af2492c009950a8043055419b85bf0606007400380890b56065c59a857100aa4d84a324017801602bc00382790b56005a00fc005003a006400384bd003e0084011d137038e07340e88fcf1f6a3d6c2c980651e61008600383cb079e5dd40ca401f8b5645940e981c9039e07547ad8fcf1f6a44dc04c83cf2356553c068401d8b2e001200dc0ad000d006605c800f036a002c0028087289a0212007c5bf0009000600080bc801b0004126400980020882003c001027100160008221000a00248b28001000e0014110800b017200340048005000e030405c80010442002c17d8011001e008404940078012001c002801b0032000411084950162002c00e801f03fa05fc92b401f9136481c011401d800208848ac9161249606cc0d4824d1f1a3f440b291ed02121f4c3e787eb0ffe0924ba740198002006c24a8009000e0014110800b00ea129c00e801f036600947db81cb0031007e0008221205e129c005801f1f6e05540078092803f00041108025035a093400f8fd0804b3e349b8880a803b000411082bf26c2495a00dc001000a088400491648033518c7ae4017800203fa008c38d0049002600080091d8e) (ReplayFast.packedGroup 2 0x120004001800c800300142df800b000a003c2b6801d0002006405c807724950006007801b000a12f42b68007000245942d58022801f004c00e80070036001400780110d6600542d58208802b001c116878b123a22b400a80d515ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38188 : (runProg 6 (evenMask 217) (s38188,get4 s38188 0) p38188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h46 h48 h64 h78 h79 h87 h94 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R Z7443 u64 64),(R u1 Z4 1)⟩,⟨Z811,(R Z4560 u106 106),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5451 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,(R Z6346 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z167 68),Z3684,Z7638,(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z5092 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z5660 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R Z6549 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3863,(R Z7733 u94 94),(R u68 Z379 68)⟩,⟨Z1282,(R (R Z5223 u23 23) u87 87),Z1282,Z1282⟩,⟨Z2057,(R (R Z5787 u106 106) u124 124),Z2057,Z2057⟩,⟨(R u121 Z2935 121),(R Z6819 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,(R (R Z4248 u23 23) u87 87),Z599,Z599⟩,⟨(R u32 Z1412 32),Z5326,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2316 u46 46),Z6074,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3209 u94 94),(R Z7144 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3506,Z7474,(R u65 Z22 65)⟩,⟨Z888,Z4644,Z888,Z888⟩,⟨Z1736,(R Z5485 u124 124),Z1736,Z1736⟩,⟨Z2675,(R Z6409 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z207 65),Z3733,Z7657,(R u65 Z207 65)⟩,⟨Z1099,(R Z5135 u124 124),Z1099,Z1099⟩,⟨Z1951,Z5698,Z1951,Z1951⟩,⟨(R u53 Z2808 53),Z6602,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R (R Z7759 u46 46) u94 94),(R u65 Z427 65)⟩,⟨Z1322,(R (R Z5256 u23 23) u87 87),Z1322,Z1322⟩,⟨(R u57 Z2102 57),(R (R Z5854 u114 114) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4298,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1471,Z5365,Z1471,Z1471⟩,⟨(R u78 Z2384 78),Z6134,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3263,(R Z7237 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R Z7512 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z947,Z4719,Z947,Z947⟩,⟨(R u107 Z1802 107),(R Z5526 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2717 u124 124),Z6474,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3780,(R Z7681 u64 64),(R u78 Z263 78)⟩,⟨Z1182,(R Z5169 u124 124),Z1182,Z1182⟩,⟨Z1982,(R Z5729 u124 124),Z1982,Z1982⟩,⟨(R Z2884 u64 64),Z6666,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z493,Z4183,(R Z7807 u64 64),Z493⟩,⟨Z1349,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1349,Z1349⟩,⟨(R u107 Z2216 107),(R Z5872 u124 124),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3038 121),(R Z6972 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4366,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 Z1511 32),Z5393,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z6194 u94 94),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3341,(R Z7333 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,(R Z7577 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z987 4),(R (R Z5069 u23 23) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z5550 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z6517 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3828,(R Z7704 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R Z5200 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2022,(R Z5763 u106 106),Z2022,Z2022⟩,⟨Z2911,Z6716,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4213 u23 23) u87 87) u106 106),(R Z7847 u64 64),(R u4 Z557 4)⟩,⟨Z1381,(R (R (R Z5307 u23 23) u87 87) u124 124),Z1381,Z1381⟩,⟨(R u107 Z2236 107),Z6010,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4509,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1608 32),(R Z5415 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,(R Z7424 u94 94),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3477,(R Z7450 u94 94),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4576 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5461 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6358,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z171 68),Z3691,(R Z7643 u94 94),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z5099 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R (R Z5666 u106 106) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z6557 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R Z7739 u94 94),(R u1 Z392 1)⟩,⟨Z1294,(R (R (R Z5229 u23 23) u87 87) u114 114),Z1294,Z1294⟩,⟨Z2068,(R Z5826 u114 114),Z2068,Z2068⟩,⟨(R u121 Z2939 121),(R Z6829 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4259,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1423,Z5332,Z1423,Z1423⟩,⟨Z2321,Z6090,Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7166 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,Z7481,(R u65 Z27 65)⟩,⟨Z911,(R (R Z4683 u114 114) u124 124),Z911,Z911⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5496 u114 114) u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3739,Z7665,(R u65 Z214 65)⟩,⟨Z1105,(R Z5142 u114 114),Z1105,Z1105⟩,⟨Z1963,(R Z5702 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6618,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R Z3950 u114 114),(R (R (R Z7765 u46 46) u64 64) u94 94),Z436⟩,⟨Z1334,(R (R (R Z5262 u23 23) u87 87) u114 114),Z1334,Z1334⟩,⟨(R u121 Z2126 121),(R Z5858 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z6916 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4308,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,(R Z5370 u124 124),Z1487,Z1487⟩,⟨(R u48 Z2403 48),Z6150,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7256 u64 64) u94 94),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R (R Z7530 u64 64) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),(R Z4728 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u53 Z2723 53),(R Z6489 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z281,Z3787,(R Z7686 u64 64),Z281⟩,⟨(R u32 Z1200 32),(R Z5182 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1998,(R Z5742 u114 114),Z1998,Z1998⟩,⟨Z2897,(R Z6674 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z520 79),Z4188,(R Z7816 u64 64),(R u79 Z520 79)⟩,⟨Z1363,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1363,Z1363⟩,⟨(R u107 Z2221 107),Z5962,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3060,(R Z6991 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z735 79),(R Z4400 u114 114),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1525 u14 14),(R Z5403 u114 114),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u48 Z2463 48),Z6214,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7595 u94 94),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),Z5074,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5564,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z6529 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3833,Z7718,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5207 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2027,(R (R Z5774 u106 106) u114 114),Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z6730 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4224 u23 23) u87 87),(R Z7852 u64 64),(R u4 Z564 4)⟩,⟨Z1391,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1391,Z1391⟩,⟨(R u107 Z2240 107),(R Z6026 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z751 79),(R Z4516 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1614 32),(R Z5421 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,Z6302,Z2581,Z2581⟩,⟨Z3413,Z7428,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z7455,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4585 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5468 u106 106),Z1706,Z1706⟩,⟨Z2665,Z6378,Z2665,Z2665⟩⟩,⟨⟨Z175,Z3708,(R Z7647 u94 94),Z175⟩,⟨Z1076,(R Z5105 u106 106),Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R Z5671 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),(R (R Z6565 u64 64) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R Z7746 u94 94),(R u1 Z401 1)⟩,⟨Z1302,(R (R Z5233 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2079,Z5831,Z2079,Z2079⟩,⟨(R u121 Z2943 121),(R (R Z6847 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4271,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1444 u124 124),Z5338,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2334,Z6102,Z2334,Z2334⟩,⟨Z3244,Z7190,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7488 u64 64),(R u65 Z31 65)⟩,⟨(R Z916 u114 114),(R Z4691 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1787 u43 43),Z5502,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2691,(R Z6446 u64 64),Z2691,Z2691⟩⟩,⟨⟨Z228,Z3759,Z7673,Z228⟩,⟨Z1118,Z5147,Z1118,Z1118⟩,⟨Z1971,(R Z5706 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4126,(R Z7786 u64 64),(R Z461 u14 14)⟩,⟨Z1338,(R (R Z5266 u23 23) u87 87),Z1338,Z1338⟩,⟨Z2145,(R Z5862 u114 114),Z2145,Z2145⟩,⟨(R u57 Z3000 57),Z6935,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4316,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),(R (R Z5376 u106 106) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2438 107),(R Z6166 u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3317,(R Z7282 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,Z7555,(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z5057 u23 23) u87 87),Z970,Z970⟩,⟨(R u4 Z1827 4),Z5538,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2727 53),(R Z6493 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3800,(R Z7691 u94 94),(R (R Z307 u15 15) u23 23)⟩,⟨Z1224,(R Z5190 u124 124),Z1224,Z1224⟩,⟨Z2005,Z5746,Z2005,Z2005⟩,⟨Z2903,(R Z6690 u46 46),Z2903,Z2903⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R (R Z4196 u23 23) u87 87),(R Z7833 u46 46),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1369,(R (R (R Z5299 u23 23) u87 87) u114 114),Z1369,Z1369⟩,⟨(R u107 Z2225 107),Z5982,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3074 u64 64),(R Z7015 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4417,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1560 32),(R Z5407 u114 114),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6238,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3373,(R Z7396 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,Z7621,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z5080,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z5575 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6534 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,(R Z7723 u46 46),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2032 48),(R (R Z5778 u106 106) u114 114),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4235 u23 23) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),Z5316,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2254 48),Z6042,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7112,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z755 79),Z4540,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1623 32),(R Z5428 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2621,Z6314,Z2621,Z2621⟩,⟨Z3420,Z7432,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7460 u64 64),(R u1 Z17 1)⟩,⟨Z879,(R Z4626 u114 114),Z879,Z879⟩,⟨Z1726,(R Z5472 u106 106),Z1726,Z1726⟩,⟨Z2670,Z6394,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3715,(R (R Z7651 u64 64) u94 94),(R u1 Z186 1)⟩,⟨Z1088,Z5113,Z1088,Z1088⟩,⟨Z1943,(R Z5693 u114 114),Z1943,Z1943⟩,⟨(R u117 Z2788 117),Z6578,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R (R Z7755 u46 46) u94 94),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z5250 u23 23) u87 87),Z1313,Z1313⟩,⟨Z2083,(R Z5835 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6868 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4290 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1450,Z5359,Z1450,Z1450⟩,⟨Z2346,Z6122,Z2346,Z2346⟩,⟨Z3258,(R Z7217 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7503,Z35⟩,⟨(R Z940 u23 23),Z4704,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1791 u43 43),(R Z5507 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6456 u94 94),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3763,(R Z7677 u64 64),(R Z253 u14 14)⟩,⟨Z1125,(R Z5156 u106 106),Z1125,Z1125⟩,⟨Z1975,(R Z5713 u106 106),Z1975,Z1975⟩,⟨Z2878,(R Z6650 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z467 78),Z4159,(R Z7795 u64 64),(R u78 Z467 78)⟩,⟨Z1342,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1342,Z1342⟩,⟨(R Z2159 u46 46),(R Z5867 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3012 57),(R Z6958 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4352,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1504 32),(R Z5380 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u79 Z2442 79),Z6182,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3323,(R Z7292 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,(R Z7566 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5062 u23 23) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5546 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6502,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3808,(R Z7695 u94 94),Z334⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5194 u23 23) u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2010,(R Z5750 u124 124),Z2010,Z2010⟩,⟨Z2907,Z6702,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4200 u23 23) u87 87),(R Z7841 u64 64),(R u4 Z548 4)⟩,⟨Z1374,(R (R Z5303 u23 23) u87 87),Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z5994,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7032 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4476 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1595 79),Z5411,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6262,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z7411,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3672,(R (R Z7629 u46 46) u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z5085 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R Z5585 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R Z6541 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3859,(R Z7728 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R (R Z5218 u23 23) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2045 48),(R Z5782 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2931 121),(R Z6792 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4243 u23 23) u87 87) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1404,Z5322,Z1404,Z1404⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6058,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3205,(R Z7127 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4548,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5446,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2635,Z6330,Z2635,Z2635⟩,⟨Z3427,Z7438,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7444 u94 94),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4565 u106 106) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z5452,Z1680,Z1680⟩,⟨Z2648,(R Z6348 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z168 68),Z3686,(R Z7639 u46 46),(R u68 Z168 68)⟩,⟨(R Z1044 u23 23),Z5094,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1903 117),Z5661,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z6550 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3864,(R Z7734 u94 94),Z384⟩,⟨Z1288,(R (R Z5224 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2059,(R Z5788 u106 106),Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z6820,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,(R (R Z4250 u23 23) u87 87),Z618,Z618⟩,⟨(R u32 Z1413 32),Z5328,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2318 u46 46),Z6078,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3211,(R Z7157 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3521,Z7476,(R u65 Z24 65)⟩,⟨Z892,Z4648,Z892,Z892⟩,⟨Z1738,Z5486,Z1738,Z1738⟩,⟨Z2677,(R Z6410 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R Z7659 u64 64),(R u65 Z208 65)⟩,⟨Z1100,Z5137,Z1100,Z1100⟩,⟨Z1952,(R Z5699 u124 124),Z1952,Z1952⟩,⟨(R u53 Z2809 53),Z6606,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R Z7760 u94 94),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5257 u23 23) u87 87),Z1328,Z1328⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5855 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2952 57),(R Z6882 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4300,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1472,(R Z5367 u114 114),Z1472,Z1472⟩,⟨(R u78 Z2394 78),Z6138,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3292,(R Z7238 u94 94),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z7521 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,Z4720,Z952,Z952⟩,⟨Z1803,Z5528,Z1803,Z1803⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6478 u46 46),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3782,(R Z7682 u46 46),(R u78 Z268 78)⟩,⟨(R u32 Z1193 32),Z5170,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1984,Z5730,Z1984,Z1984⟩,⟨(R Z2885 u64 64),(R Z6669 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4185,Z7810,(R Z514 u15 15)⟩,⟨Z1358,(R (R (R Z5286 u23 23) u87 87) u114 114),Z1358,Z1358⟩,⟨(R u107 Z2217 107),(R Z5914 u94 94),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z6973,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4368,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1513 32),(R Z5394 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u79 Z2447 79),Z6202,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3351,(R Z7342 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3635,(R Z7578 u94 94),(R u4 Z150 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z5560 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R Z6518 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3829,(R Z7708 u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5204 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R Z5764 u106 106),Z2024,Z2024⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7848 u64 64),(R u4 Z560 4)⟩,⟨Z1388,(R (R Z5308 u23 23) u87 87),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z6014 u46 46),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4510,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1609 32),(R Z5416 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2572,Z6286,Z2572,Z2572⟩,⟨Z3388,Z7425,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3481,(R (R Z7452 u64 64) u94 94),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R Z4579 u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6361 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z172 68),Z3692,(R Z7644 u94 94),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z5100,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R Z5667 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),(R Z6558 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3874,(R (R Z7740 u64 64) u94 94),(R u1 Z395 1)⟩,⟨Z1296,(R (R Z5230 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2072,(R Z5827 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2940 121),Z6833,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4260,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1441 u96 96),(R Z5334 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2322,Z6094,Z2322,Z2322⟩,⟨(R Z3235 u64 64),(R (R Z7169 u46 46) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7482 u64 64),(R u65 Z28 65)⟩,⟨(R Z913 u114 114),(R (R Z4684 u114 114) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5498 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2684,Z6430,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R Z7666 u64 64),(R u65 Z218 65)⟩,⟨Z1108,Z5143,Z1108,Z1108⟩,⟨Z1965,Z5703,Z1965,Z1965⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R Z3963 u124 124),(R (R Z7767 u64 64) u94 94),Z440⟩,⟨(R Z1335 u94 94),(R (R Z5263 u23 23) u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5859 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),(R Z6931 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4310,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1495 u94 94),Z5371,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2404 48),(R Z6154 u46 46),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7264 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7538 u64 64),Z88⟩,⟨Z967,Z4730,Z967,Z967⟩,⟨Z1818,(R Z5532 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z6490 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3789,(R Z7687 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R Z5184 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2899,Z6678,Z2899,Z2899⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4190 u23 23) u87 87),(R Z7822 u64 64),(R u107 Z523 107)⟩,⟨Z1364,(R (R Z5290 u23 23) u87 87),Z1364,Z1364⟩,⟨(R u107 Z2222 107),Z5970,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3061,(R Z6993 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u79 Z736 79),Z4408,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1553,(R Z5404 u114 114),Z1553,Z1553⟩,⟨(R u48 Z2472 48),(R Z6218 u46 46),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3357,(R Z7387 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R (R Z7596 u64 64) u94 94),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),Z5076,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5565,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z6530 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R Z7719 u46 46),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5208 u23 23) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2028,(R (R Z5775 u106 106) u114 114),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R Z6747 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4230 u23 23) u87 87) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R (R Z5312 u23 23) u87 87),Z1392,Z1392⟩,⟨(R u107 Z2241 107),(R Z6028 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7081 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z752 79),Z4524,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1617 32),Z5423,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,Z6306,Z2582,Z2582⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z7456,(R u1 Z14 1)⟩,⟨Z859,(R Z4586 u106 106),Z859,Z859⟩,⟨Z1712,(R Z5469 u106 106),Z1712,Z1712⟩,⟨Z2666,Z6382,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3710,(R (R Z7648 u46 46) u94 94),(R u1 Z176 1)⟩,⟨Z1079,Z5107,Z1079,Z1079⟩,⟨Z1919,Z5683,Z1919,Z1919⟩,⟨(R u117 Z2782 117),(R (R Z6566 u64 64) u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3878,(R (R Z7747 u64 64) u94 94),(R u1 Z402 1)⟩,⟨Z1305,(R (R Z5234 u23 23) u87 87),Z1305,Z1305⟩,⟨(R Z2080 u112 112),(R Z5832 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2944 121),(R Z6855 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4274 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5339,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2342,Z6110,Z2342,Z2342⟩,⟨Z3246,Z7193,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7499,(R u65 Z32 65)⟩,⟨Z917,(R Z4692 u114 114),Z917,Z917⟩,⟨Z1788,(R Z5503 u124 124),Z1788,Z1788⟩,⟨Z2692,Z6450,Z2692,Z2692⟩⟩,⟨⟨(R Z249 u14 14),Z3760,(R Z7674 u46 46),(R Z249 u14 14)⟩,⟨Z1121,(R Z5153 u106 106),Z1121,Z1121⟩,⟨Z1972,Z5707,Z1972,Z1972⟩,⟨(R u117 Z2844 117),(R Z6638 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4132,(R Z7787 u46 46),(R Z462 u14 14)⟩,⟨(R Z1339 u94 94),(R (R Z5267 u23 23) u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨(R u57 Z3001 57),Z6937,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4332 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,(R Z5377 u106 106),Z1499,Z1499⟩,⟨(R u107 Z2439 107),Z6170,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3318,(R Z7286 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3614,(R Z7556 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5058 u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5539 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6494 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3801,(R Z7692 u94 94),(R u79 Z316 79)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5191 u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2007,(R Z5747 u124 124),Z2007,Z2007⟩,⟨Z2904,(R Z6694 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4197 u23 23) u87 87),Z7835,(R u107 Z535 107)⟩,⟨Z1370,(R (R (R (R Z5300 u23 23) u87 87) u114 114) u124 124),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z5986,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4419,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1566,Z5408,Z1566,Z1566⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6250,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R Z7622 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z5082 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R Z5576 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6536 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,Z7724,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5214 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,(R Z5779 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6782,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4236 u23 23) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R Z5317 u106 106),Z1398,Z1398⟩,⟨(R u48 Z2259 48),Z6046,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3183 u46 46),(R Z7117 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4544 u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5429,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2622,Z6318,Z2622,Z2622⟩,⟨Z3422,(R Z7433 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7467 u64 64),(R u1 Z18 1)⟩,⟨Z882,(R Z4628 u114 114),Z882,Z882⟩,⟨Z1729,(R Z5482 u114 114),Z1729,Z1729⟩,⟨Z2671,(R Z6398 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z187 1),Z3726,Z7654,(R u1 Z187 1)⟩,⟨Z1090,Z5114,Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z5694 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),(R Z6586 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R Z7756 u94 94),(R u65 Z421 65)⟩,⟨Z1314,(R (R (R Z5252 u23 23) u87 87) u114 114),Z1314,Z1314⟩,⟨(R u57 Z2089 57),(R Z5836 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z6873 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4291 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1453,(R Z5360 u124 124),Z1453,Z1453⟩,⟨Z2347,Z6126,Z2347,Z2347⟩,⟨Z3259,(R Z7226 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,Z7506,(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨(R u107 Z1793 107),Z5508,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6458,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3775,(R Z7678 u46 46),(R Z254 u14 14)⟩,⟨(R Z1126 u94 94),(R Z5166 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,(R (R Z5714 u106 106) u124 124),Z1976,Z1976⟩,⟨(R Z2880 u64 64),Z6654,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4175,(R Z7802 u64 64),(R u78 Z472 78)⟩,⟨Z1346,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1346,Z1346⟩,⟨Z2160,Z5868,Z2160,Z2160⟩,⟨(R u57 Z3014 57),Z6965,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4356,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1505,(R Z5381 u106 106),Z1505,Z1505⟩,⟨(R u79 Z2443 79),Z6186,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7568 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5547 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z6506,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R (R Z7696 u64 64) u94 94),(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5196 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2012,(R Z5751 u124 124),Z2012,Z2012⟩,⟨Z2908,(R Z6706 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4208 u23 23) u87 87),(R Z7842 u64 64),(R u4 Z551 4)⟩,⟨Z1375,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z5998,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7033 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1598 79),(R Z5412 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6266,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,Z7414,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R Z7633 u94 94),(R u68 Z164 68)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5586,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z6542 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3860,(R (R Z7729 u46 46) u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5219 u23 23) u87 87) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2047 48),(R (R Z5783 u106 106) u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2932 121),Z6797,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4244 u23 23) u87 87) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1405 32),Z5323,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2295,(R Z6061 u94 94),Z2295,Z2295⟩,⟨(R Z3206 u94 94),(R Z7128 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4549,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5448 u114 114),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2639,(R Z6334 u46 46),Z2639,Z2639⟩,⟨Z3428,Z7439,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R Z7447 u94 94),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4568 u106 106) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5453,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6350,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z169 68),Z3689,Z7640,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z5096 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),Z5662,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R (R Z6553 u46 46) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3866,(R Z7735 u94 94),Z387⟩,⟨Z1291,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1291,Z1291⟩,⟨Z2060,(R Z5824 u114 114),Z2060,Z2060⟩,⟨(R u121 Z2937 121),Z6827,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,(R (R Z4252 u23 23) u87 87),Z619,Z619⟩,⟨Z1418,Z5329,Z1418,Z1418⟩,⟨(R Z2319 u46 46),Z6082,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7162 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,Z7477,(R u65 Z25 65)⟩,⟨Z895,(R Z4676 u114 114),Z895,Z895⟩,⟨(R Z1760 u106 106),Z5487,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3737,Z7660,(R u65 Z212 65)⟩,⟨Z1101,(R Z5138 u106 106),Z1101,Z1101⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3911,(R (R Z7762 u64 64) u94 94),(R u65 Z430 65)⟩,⟨Z1329,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1329,Z1329⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5856 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2953 57),(R Z6883 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4302 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z5368,Z1473,Z1473⟩,⟨(R (R Z2395 u106 106) u112 112),Z6142,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7247 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R Z7522 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R Z4724 u124 124),Z958,Z958⟩,⟨(R u107 Z1805 107),(R Z5529 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2721 53),Z6482,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3783,(R (R Z7684 u46 46) u64 64),(R u78 Z274 78)⟩,⟨(R u32 Z1196 32),Z5171,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1986,(R Z5739 u114 114),Z1986,Z1986⟩,⟨Z2893,(R Z6670 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4186,(R Z7811 u64 64),(R (R Z515 u15 15) u43 43)⟩,⟨Z1359,(R (R Z5287 u23 23) u87 87),Z1359,Z1359⟩,⟨(R u107 Z2219 107),Z5954,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3040 121),(R Z6981 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4384 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1515 32),Z5395,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 Z2459 48),Z6206,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3352,(R Z7352 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R Z7587 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R (R Z5071 u23 23) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z6522,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3830,(R Z7711 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5205 u23 23) u87 87) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2025,(R (R Z5765 u106 106) u124 124),Z2025,Z2025⟩,⟨(R u57 Z2917 57),Z6720,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4215 u23 23) u87 87) u106 106),(R (R Z7850 u46 46) u64 64),(R u4 Z561 4)⟩,⟨Z1389,(R (R Z5309 u23 23) u87 87),Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z6018,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7070,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4511,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1611 32),Z5417,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2573,Z6294,Z2573,Z2573⟩,⟨Z3390,Z7426,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7453,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4580 u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5463,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6362 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z173 68),Z3696,(R Z7645 u94 94),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z5101,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R Z6561 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,(R Z7742 u94 94),(R u1 Z396 1)⟩,⟨Z1299,(R (R Z5231 u23 23) u87 87),Z1299,Z1299⟩,⟨(R Z2077 u112 112),(R Z5829 u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2941 121),(R Z6838 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4265,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5336,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2323,(R Z6098 u64 64),Z2323,Z2323⟩,⟨Z3237,(R Z7171 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R (R Z7485 u46 46) u64 64),(R u65 Z29 65)⟩,⟨(R Z914 u114 114),(R Z4688 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨Z2689,(R Z6434 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7671,(R u65 Z219 65)⟩,⟨Z1114,(R Z5145 u124 124),Z1114,Z1114⟩,⟨Z1966,Z5704,Z1966,Z1966⟩,⟨(R u117 Z2834 117),(R Z6626 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z450,(R (R Z4122 u23 23) u87 87),(R (R Z7768 u64 64) u94 94),Z450⟩,⟨(R Z1336 u94 94),(R (R Z5264 u23 23) u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2138,(R (R Z5860 u114 114) u124 124),Z2138,Z2138⟩,⟨(R u121 Z2979 121),Z6933,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4311,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1496 u94 94),Z5372,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2409 48),Z6158,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7271 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7541,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),Z4731,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1822 4),Z5534,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z6491 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3793,(R Z7688 u94 94),(R Z303 u15 15)⟩,⟨(R Z1205 u23 23),Z5186,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2003,(R Z5744 u124 124),Z2003,Z2003⟩,⟨Z2901,Z6682,Z2901,Z2901⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R (R Z4192 u23 23) u87 87),(R Z7826 u64 64),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1367,(R (R Z5291 u23 23) u87 87),Z1367,Z1367⟩,⟨(R u107 Z2223 107),Z5974,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3072,(R (R Z7000 u64 64) u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z737 79),(R Z4412 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1554 32),(R (R Z5405 u114 114) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6226,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3359,(R Z7391 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R Z7604 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z5077,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z5573 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z6531 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,Z7720,(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R Z5210 u23 23) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2029,(R (R (R Z5776 u106 106) u114 114) u124 124),Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z6763 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4232 u23 23) u87 87) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,Z5313,Z1393,Z1393⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R Z7094 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4536,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1618 32),(R Z5425 u114 114),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2585,(R Z6309 u94 94),Z2585,Z2585⟩,⟨Z3417,(R Z7430 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7457 u46 46),(R u1 Z15 1)⟩,⟨Z864,(R Z4587 u106 106),Z864,Z864⟩,⟨Z1720,(R (R Z5470 u106 106) u124 124),Z1720,Z1720⟩,⟨Z2667,(R Z6386 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3712,(R Z7649 u94 94),(R u1 Z180 1)⟩,⟨Z1081,Z5111,Z1081,Z1081⟩,⟨Z1924,(R Z5684 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2783 117),(R (R Z6568 u64 64) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3879,(R (R Z7753 u64 64) u94 94),(R u1 Z405 1)⟩,⟨Z1310,(R (R Z5247 u23 23) u87 87),Z1310,Z1310⟩,⟨(R Z2081 u112 112),Z5833,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2945 121),Z6858,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4275 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5353 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2344,Z6114,Z2344,Z2344⟩,⟨Z3247,(R Z7201 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R Z7500 u64 64),(R u65 Z33 65)⟩,⟨Z932,(R Z4699 u124 124),Z932,Z932⟩,⟨(R Z1789 u43 43),Z5505,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2698,(R Z6453 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R Z250 u14 14),Z3761,Z7675,(R Z250 u14 14)⟩,⟨(R Z1123 u94 94),(R (R Z5154 u106 106) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R Z5709 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z6642,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,Z4147,(R Z7790 u64 64),Z464⟩,⟨(R Z1340 u94 94),(R (R (R Z5269 u23 23) u87 87) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2157 u46 46),Z5865,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3003 57),Z6940,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4346 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1501 32),(R Z5378 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),Z6174,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3319,(R (R Z7289 u46 46) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3615,(R Z7560 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5059 u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6497,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3803,(R (R Z7693 u46 46) u94 94),(R u79 Z322 79)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5192,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2008,Z5748,Z2008,Z2008⟩,⟨Z2905,(R (R Z6698 u46 46) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R (R Z4198 u23 23) u87 87),(R Z7836 u64 64),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1372,(R (R (R Z5301 u23 23) u87 87) u114 114),Z1372,Z1372⟩,⟨(R u107 Z2228 107),(R Z5989 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3077 u64 64),(R Z7026 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4420,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1591 79),(R Z5409 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6253 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7401 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,Z7625,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z5083,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z6537 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,Z7725,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5216 u23 23) u87 87) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2038 48),(R (R Z5780 u106 106) u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2929 57),Z6784,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4238 u23 23) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1400 32),Z5319,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u48 Z2261 48),Z6050,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3196,(R Z7118 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5430,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2623,Z6322,Z2623,Z2623⟩,⟨Z3424,(R Z7434 u94 94),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7468,(R u65 Z20 65)⟩,⟨Z885,Z4636,Z885,Z885⟩,⟨Z1734,Z5483,Z1734,Z1734⟩,⟨Z2673,Z6402,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3729,Z7655,(R u65 Z202 65)⟩,⟨Z1093,Z5127,Z1093,Z1093⟩,⟨(R Z1948 u46 46),(R (R Z5695 u114 114) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R Z7757 u94 94),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5254 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u57 Z2093 57),Z5837,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),(R Z6877 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4295,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1469,Z5361,Z1469,Z1469⟩,⟨Z2382,(R Z6129 u94 94),Z2382,Z2382⟩,⟨Z3260,(R Z7228 u94 94),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7510,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u23 23),Z4716,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u107 Z1796 107),Z5521,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2715 u114 114),Z6462,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u78 Z256 78),Z3776,Z7679,(R u78 Z256 78)⟩,⟨(R Z1127 u94 94),Z5167,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R Z5716 u106 106),Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R Z6658 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4176,Z7803,(R u78 Z478 78)⟩,⟨Z1347,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1347,Z1347⟩,⟨(R Z2161 u46 46),(R Z5869 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),Z6966,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4360 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1507,(R Z5391 u114 114),Z1507,Z1507⟩,⟨(R u107 Z2444 107),Z6190,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3621,Z7572,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R (R Z5065 u23 23) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R (R Z5548 u106 106) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6510,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3826,Z7699,(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),(R (R Z5197 u23 23) u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2013,Z5752,Z2013,Z2013⟩,⟨Z2909,(R Z6708 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4210 u23 23) u87 87),(R Z7844 u46 46),(R u4 Z554 4)⟩,⟨Z1376,(R (R Z5305 u23 23) u87 87),Z1376,Z1376⟩,⟨(R u107 Z2234 107),Z6002,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4500,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5413,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R Z7422 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,Z7634,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z5087,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z5658,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),(R Z6545 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3861,(R Z7731 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5220 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2050 48),(R Z5784 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2933 121),Z6798,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4246 u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),(R Z5324 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2308,(R Z6062 u94 94),Z2308,Z2308⟩,⟨(R Z3207 u94 94),(R (R Z7133 u46 46) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4551,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3430,(R Z7440 u46 46),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3447,(R Z7448 u94 94),(R u1 Z8 1)⟩,⟨Z833,(R Z4572 u106 106),Z833,Z833⟩,⟨(R u65 Z1692 65),Z5456,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6354,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z170 68),Z3690,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z5098,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R Z7736 u94 94),(R u1 Z389 1)⟩,⟨Z1293,(R (R Z5227 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2062,(R (R Z5825 u114 114) u124 124),Z2062,Z2062⟩,⟨(R u121 Z2938 121),(R Z6828 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4256,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1422,(R Z5330 u106 106),Z1422,Z1422⟩,⟨(R Z2320 u46 46),(R Z6086 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z7165,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,(R Z7478 u64 64),(R u65 Z26 65)⟩,⟨Z901,(R (R Z4682 u114 114) u124 124),Z901,Z901⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5494 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2680,Z6422,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3738,Z7662,(R u65 Z213 65)⟩,⟨Z1103,Z5140,Z1103,Z1103⟩,⟨Z1961,Z5701,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z6614 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3935 u106 106),(R (R Z7763 u46 46) u94 94),(R u65 Z431 65)⟩,⟨Z1330,(R (R Z5260 u23 23) u87 87),Z1330,Z1330⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5857 u114 114) u124 124),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2954 57),(R Z6900 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4303 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,Z5369,Z1484,Z1484⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7248 u94 94),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R (R Z7527 u46 46) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u87 87),(R Z4727 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u107 Z1808 107),Z5530,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2722 53),Z6486,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,Z3784,Z7685,Z277⟩,⟨(R u32 Z1197 32),(R Z5179 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1995,(R Z5741 u114 114),Z1995,Z1995⟩,⟨Z2895,(R Z6672 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4187,(R (R Z7814 u46 46) u64 64),(R (R Z518 u15 15) u43 43)⟩,⟨Z1362,(R (R Z5288 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2220 107),Z5958,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z6982 u94 94),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4392,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1518,Z5396,Z1518,Z1518⟩,⟨(R u48 Z2461 48),Z6210,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3353,(R (R Z7361 u64 64) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R Z7588 u94 94),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R (R Z5072 u23 23) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),(R Z5563 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z6526,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3832,(R Z7717 u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),(R (R Z5206 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2026,(R Z5767 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4216 u23 23) u87 87) u106 106),(R (R Z7851 u46 46) u64 64),(R u4 Z563 4)⟩,⟨Z1390,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z6022,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7073,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1612 32),Z5419,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z3412,Z7427,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7454,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4584 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5465 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6370,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z174 68),Z3707,(R Z7646 u94 94),(R u68 Z174 68)⟩,⟨(R Z1070 u87 87),Z5103,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),(R Z6562 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R (R Z7744 u46 46) u94 94),(R u1 Z398 1)⟩,⟨Z1300,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1300,Z1300⟩,⟨(R Z2078 u112 112),Z5830,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2942 121),(R Z6839 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4267,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5337 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2325,(R Z6100 u64 64),Z2325,Z2325⟩,⟨Z3243,(R Z7187 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7487 u64 64),(R u65 Z30 65)⟩,⟨(R Z915 u114 114),(R Z4690 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1771,(R Z5500 u124 124),Z1771,Z1771⟩,⟨Z2690,Z6442,Z2690,Z2690⟩⟩,⟨⟨Z225,Z3758,(R Z7672 u64 64),Z225⟩,⟨Z1115,Z5146,Z1115,Z1115⟩,⟨Z1968,(R Z5705 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2835 117),Z6630,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z456,(R (R Z4124 u23 23) u87 87),(R Z7781 u64 64),Z456⟩,⟨(R Z1337 u94 94),(R (R (R Z5265 u23 23) u87 87) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2140,(R (R Z5861 u114 114) u124 124),Z2140,Z2140⟩,⟨Z2999,Z6934,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z687 78),Z4312,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1497 u94 94),(R Z5374 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2415,Z6162,Z2415,Z2415⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7277 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3603,(R Z7551 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),Z4732,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1825 4),(R Z5536 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z6492 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3799,(R Z7689 u94 94),(R (R Z306 u15 15) u23 23)⟩,⟨Z1221,Z5189,Z1221,Z1221⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨Z2902,(R Z6686 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4194 u23 23) u87 87),(R Z7831 u64 64),(R u79 Z531 79)⟩,⟨Z1368,(R (R (R Z5298 u23 23) u87 87) u114 114),Z1368,Z1368⟩,⟨(R u107 Z2224 107),Z5978,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3073 u64 64),(R Z7008 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4416,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1557 32),(R Z5406 u114 114),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6234,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3372,(R (R Z7394 u46 46) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R Z7617 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z5078 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R (R Z5574 u114 114) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z6533 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R Z7722 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z5211 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,(R (R Z5777 u106 106) u114 114),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z6778 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4234 u23 23) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,Z5315,Z1394,Z1394⟩,⟨(R u48 Z2253 48),Z6034,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7108 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z754 79),Z4538,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1620 32),Z5427,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,(R Z6310 u94 94),Z2613,Z2613⟩,⟨Z3418,Z7431,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7459,(R u1 Z16 1)⟩,⟨Z873,(R Z4588 u106 106),Z873,Z873⟩,⟨Z1723,(R Z5471 u106 106),Z1723,Z1723⟩,⟨Z2668,Z6390,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z181 1),Z3713,(R Z7650 u94 94),(R u1 Z181 1)⟩,⟨Z1087,(R Z5112 u124 124),Z1087,Z1087⟩,⟨Z1937,Z5686,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6570,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R Z7754 u94 94),(R u65 Z415 65)⟩,⟨Z1311,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1311,Z1311⟩,⟨(R Z2082 u112 112),Z5834,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2946,(R Z6862 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z634 78),(R Z4276 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,(R Z5357 u114 114),Z1447,Z1447⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨Z3257,(R Z7214 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7502 u94 94),(R u65 Z34 65)⟩,⟨(R Z938 u23 23),(R Z4700 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1790 u43 43),(R Z5506 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2699,(R Z6454 u94 94),Z2699,Z2699⟩⟩,⟨⟨Z251,Z3762,Z7676,Z251⟩,⟨(R Z1124 u94 94),(R Z5155 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R Z5712 u106 106),Z1974,Z1974⟩,⟨Z2859,Z6646,Z2859,Z2859⟩⟩,⟨⟨(R Z466 u14 14),Z4157,(R (R Z7793 u46 46) u64 64),(R Z466 u14 14)⟩,⟨Z1341,(R (R (R (R Z5271 u23 23) u87 87) u106 106) u114 114),Z1341,Z1341⟩,⟨(R Z2158 u46 46),(R Z5866 u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4350,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1502 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2441,Z6178,Z2441,Z2441⟩,⟨Z3321,(R Z7291 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3616,(R (R Z7563 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5061 u23 23) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5541,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z6498,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3806,(R Z7694 u94 94),(R Z330 u87 87)⟩,⟨(R Z1231 u87 87),(R (R Z5193 u23 23) u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2009,Z5749,Z2009,Z2009⟩,⟨Z2906,(R (R Z6700 u46 46) u64 64),Z2906,Z2906⟩⟩,⟨⟨Z546,(R (R Z4199 u23 23) u87 87),(R (R Z7839 u46 46) u64 64),Z546⟩,⟨Z1373,(R (R (R Z5302 u23 23) u87 87) u114 114),Z1373,Z1373⟩,⟨(R u107 Z2230 107),(R Z5990 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3078 u64 64),(R Z7030 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1592,Z5410,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6254 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R Z7410 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,(R Z7626 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z5084,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z5584 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R Z6538 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3858,(R Z7726 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R (R Z5217 u23 23) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2044 48),(R Z5781 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),Z6787,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4242 u23 23) u87 87) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1401 32),(R Z5321 u114 114),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2266 u43 43),Z6054,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3198,(R Z7124 u46 46),Z3198,Z3198⟩⟩,⟨⟨Z758,Z4547,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z5443,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2634,Z6326,Z2634,Z2634⟩,⟨Z3425,Z7435,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7473 u64 64),(R u65 Z21 65)⟩,⟨Z887,(R Z4640 u124 124),Z887,Z887⟩,⟨Z1735,Z5484,Z1735,Z1735⟩,⟨Z2674,Z6406,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R Z7656 u46 46),(R u65 Z206 65)⟩,⟨Z1098,Z5130,Z1098,Z1098⟩,⟨(R Z1949 u46 46),(R Z5697 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R (R Z7758 u64 64) u94 94),(R u65 Z424 65)⟩,⟨Z1317,(R (R (R Z5255 u23 23) u87 87) u124 124),Z1317,Z1317⟩,⟨(R u57 Z2100 57),(R Z5853 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z6879 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4296,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨(R u78 Z2383 78),(R Z6130 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3261,Z7232,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R Z7511 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u23 23),Z4717,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u107 Z1799 107),Z5524,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6470,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3778,Z7680,(R u78 Z262 78)⟩,⟨(R Z1128 u94 94),Z5168,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1981,Z5728,Z1981,Z1981⟩,⟨(R Z2883 u64 64),Z6662,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4178 u124 124),Z7806,(R Z490 u106 106)⟩,⟨Z1348,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1348,Z1348⟩,⟨(R Z2162 u46 46),Z5871,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z6970 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4364,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1509,Z5392,Z1509,Z1509⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z6193 u94 94),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3339,(R Z7306 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3632,Z7573,(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5067 u23 23) u87 87) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z5549 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6514,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3827,(R Z7701 u46 46),(R u4 Z340 4)⟩,⟨Z1235,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1235,Z1235⟩,⟨Z2016,(R (R Z5762 u106 106) u114 114),Z2016,Z2016⟩,⟨Z2910,(R Z6710 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4212 u23 23) u87 87),(R (R Z7845 u46 46) u64 64),(R u4 Z555 4)⟩,⟨Z1377,(R (R Z5306 u23 23) u87 87),Z1377,Z1377⟩,⟨(R u107 Z2235 107),Z6006,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4504 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1607 32),Z5414,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,Z7423,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,Z7637,(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z5090,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),Z5659,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R Z6546 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3862,(R Z7732 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5221 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z5785 u106 106),Z2053,Z2053⟩,⟨(R u121 Z2934 121),(R Z6805 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4247 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1407 32),Z5325,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2313,Z6070,Z2313,Z2313⟩,⟨(R Z3208 u94 94),(R (R Z7136 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4552,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u1 Z1663 1),Z5450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6342,Z2646,Z2646⟩,⟨Z3441,Z7441,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38188 ok38188)
