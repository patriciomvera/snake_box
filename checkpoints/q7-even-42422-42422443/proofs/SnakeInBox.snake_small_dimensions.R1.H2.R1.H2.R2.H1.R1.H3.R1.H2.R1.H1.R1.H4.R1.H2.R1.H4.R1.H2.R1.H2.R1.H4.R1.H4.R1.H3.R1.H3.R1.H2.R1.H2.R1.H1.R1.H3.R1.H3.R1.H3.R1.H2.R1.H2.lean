import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s10511 : Store4 := (node (node (node (node (node (lf 1204363) (lf 14698569875) (lf 139653278580836) (lf 1204363)) (node (lf 10773348927599102173218) (lf 9224444023323630321834) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12550824083) (lf 974951) (lf 12550824083) (lf 12550824083)) (node (lf 140200551866551) (lf 3490139) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1206988890464952330) (lf 8523604047) (lf 1022408384810631188) (lf 1206988890464952330)) (node (lf 15637749927) (lf 15906676909) (lf 15637749927) (lf 15637749927)) (node (lf 7010591510958326464662) (lf 208915598884924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600707) (lf 3391859) (lf 14161600707) (lf 14161600707))) (node (node (lf 7748434236364146507923) (lf 9003074083391570215076) (lf 1022431475360464928) (lf 7748434236364146507923)) (node (lf 12550758539) (lf 17114718415) (lf 12550758539) (lf 12550758539)) (node (lf 94905178124558541550665770) (lf 141304359002353) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663051) (lf 3408255) (lf 1663051) (lf 1663051))) (node (node (lf 14832378005) (lf 892971) (lf 1044959921273897028) (lf 14832378005)) (node (lf 1071961176731336846) (lf 2007267) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 68723570810925) (lf 3162407) (lf 68723570810925) (lf 68723570810925)) (node (lf 59928551661581) (lf 125358016593996) (lf 59928551661581) (lf 59928551661581)))) (node (node (node (lf 17717067792) (lf 1558312547386998810) (lf 1022405085738827788) (lf 17717067792)) (node (lf 1026919682362613922) (lf 7584194605) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 31339638464533) (lf 17114783927) (lf 31339638464533) (lf 31339638464533)) (node (lf 1564855) (lf 3408231) (lf 1564855) (lf 1564855))) (node (node (lf 13758734477) (lf 17114587343) (lf 1022421578950361108) (lf 13758734477)) (node (lf 12416589993) (lf 1957999) (lf 12416589993) (lf 12416589993)) (node (lf 1515577) (lf 9445872513900345000124) (lf 1515577) (lf 1515577)) (node (lf 112163609419970) (lf 3252619) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 12416393367) (lf 9076870068535266394278) (lf 1022418281623388198) (lf 12416393367)) (node (lf 97318390243469) (lf 13577312605488510795824) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224227824150620029082) (lf 3416479) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13893214411) (lf 3539327) (lf 13893214411) (lf 13893214411))) (node (node (lf 14966595739) (lf 811083) (lf 7674701306558673305632) (lf 14966595739)) (node (lf 16174686381) (lf 2023603) (lf 16174686381) (lf 16174686381)) (node (lf 16980091067) (lf 3359035) (lf 16980091067) (lf 16980091067)) (node (lf 8707854107422429315212) (lf 125358150811726) (lf 8707854107422429315212) (lf 8707854107422429315212)))) (node (node (node (lf 1646761) (lf 9224371956382669815962) (lf 1022421578413490188) (lf 1646761)) (node (lf 15503646887) (lf 8389500973) (lf 15503646887) (lf 15503646887)) (node (lf 101716973625493) (lf 1007707) (lf 101716973625493) (lf 101716973625493)) (node (lf 4228358201) (lf 3506539) (lf 4228358201) (lf 4228358201))) (node (node (lf 2214731789) (lf 1892579) (lf 1022405086678351898) (lf 2214731789)) (node (lf 3959791659) (lf 8523735143) (lf 3959791659) (lf 3959791659)) (node (lf 101717040758936) (lf 14093884496544902529118) (lf 101717040758936) (lf 101717040758936)) (node (lf 6912860231) (lf 3375485) (lf 6912860231) (lf 6912860231))) (node (node (lf 1269899) (lf 132506789404901) (lf 1022421581366280248) (lf 1269899)) (node (lf 8707709974640019669132) (lf 141303419117745) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1548349) (lf 3227913) (lf 1548349) (lf 1548349)) (node (lf 13893198019) (lf 125356405981236) (lf 13893198019) (lf 13893198019))) (node (node (lf 14966513807) (lf 1941707) (lf 1153025970560024632) (lf 14966513807)) (node (lf 12282405043) (lf 9224480056518695862450) (lf 12282405043) (lf 12282405043)) (node (lf 16980091053) (lf 3506491) (lf 16980091053) (lf 16980091053)) (node (lf 8781650092566125297806) (lf 1867876) (lf 8781650092566125297806) (lf 8781650092566125297806)))) (node (node (node (lf 13624270987) (lf 16980353229) (lf 1022424877082640398) (lf 13624270987)) (node (lf 7046832169) (lf 16175177933) (lf 7046832169) (lf 7046832169)) (node (lf 9002857884217955877012) (lf 2056411) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1441185969646010416) (lf 3457393) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 1204243) (lf 13134568226422340206660) (lf 1022420480244023328) (lf 1204243)) (node (lf 11611234443) (lf 17114734831) (lf 11611234443) (lf 11611234443)) (node (lf 33539064487963) (lf 9445881521099734106334) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638012103) (lf 3473789) (lf 15638012103) (lf 15638012103))) (node (node (lf 14698373275) (lf 1080992019110232232) (lf 1044959920737026108) (lf 14698373275)) (node (lf 855780697633505422) (lf 811059) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 33539064504365) (lf 3227925) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698504331) (lf 1523770) (lf 14698504331) (lf 14698504331))) (node (node (lf 11208532131) (lf 1958059) (lf 11208532131) (lf 11208532131)) (node (lf 12550856883) (lf 2023543) (lf 12550856883) (lf 12550856883)) (node (lf 8523341879) (lf 3457357) (lf 8523341879) (lf 8523341879)) (node (lf 1080978823360118984) (lf 2080894) (lf 1080978823360118984) (lf 1080978823360118984))))) (node (node (node (node (lf 1597587) (lf 565269) (lf 1022395190134030348) (lf 1597587)) (node (lf 99517413499043) (lf 7584194661) (lf 99517413499043) (lf 99517413499043)) (node (lf 1482805) (lf 7986798647) (lf 1482805) (lf 1482805)) (node (lf 1564859) (lf 3424613) (lf 1564859) (lf 1564859))) (node (node (lf 1207006484530069517) (lf 140202699612367) (lf 1022413882368851988) (lf 1207006484530069517)) (node (lf 11879653541) (lf 16980484301) (lf 11879653541) (lf 11879653541)) (node (lf 9076653869361651925158) (lf 1711436586065690684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161633475) (lf 3424627) (lf 14161633475) (lf 14161633475))) (node (node (lf 151736094466066) (lf 108203214782563847118798918) (lf 1022439171941974048) (lf 151736094466066)) (node (lf 1417261) (lf 2089199) (lf 1417261) (lf 1417261)) (node (lf 94905178124558541550665754) (lf 17249059068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5302231115) (lf 3441023) (lf 5302231115) (lf 5302231115))) (node (node (lf 14832377997) (lf 909411) (lf 1044959922079203408) (lf 14832377997)) (node (lf 1071961176328683662) (lf 2007251) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 103916399665325) (lf 3375405) (lf 103916399665325) (lf 103916399665325)) (node (lf 12249124497688531386436) (lf 126457528238156) (lf 12249124497688531386436) (lf 12249124497688531386436)))) (node (node (node (lf 1646737) (lf 9224371956933029675210) (lf 1022408384273760268) (lf 1646737)) (node (lf 1368103) (lf 8389501029) (lf 1368103) (lf 1368103)) (node (lf 33538661720085) (lf 16577781943) (lf 33538661720085) (lf 33538661720085)) (node (lf 17114325175) (lf 3506535) (lf 17114325175) (lf 17114325175))) (node (node (lf 1695887) (lf 827491) (lf 1044959918052671508) (lf 1695887)) (node (lf 15637815465) (lf 7584211047) (lf 15637815465) (lf 15637815465)) (node (lf 3825655861) (lf 9445872513899808129212) (lf 3825655861) (lf 3825655861)) (node (lf 125357748953282) (lf 3449251) (lf 125357748953282) (lf 125357748953282))) (node (node (lf 12416393365) (lf 9076870067985174806694) (lf 1022420481317765168) (lf 12416393365)) (node (lf 6936768500368374268044) (lf 13577312604388730732592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224227824150619963546) (lf 3514795) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13758980291) (lf 1409068) (lf 13758980291) (lf 13758980291))) (node (node (lf 14966595735) (lf 811051) (lf 7010609514903689986084) (lf 14966595735)) (node (lf 1466419) (lf 1859795) (lf 1466419) (lf 1466419)) (node (lf 12685058221) (lf 3391803) (lf 12685058221) (lf 12685058221)) (node (lf 122609573945487) (lf 1785946) (lf 122609573945487) (lf 122609573945487)))) (node (node (node (lf 109962438312080) (lf 139103053766861) (lf 1044959917515800588) (lf 109962438312080)) (node (lf 1035927981128999074) (lf 7315497005) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 134702591025317) (lf 1007675) (lf 134702591025317) (lf 134702591025317)) (node (lf 4228358177) (lf 3285391) (lf 4228358177) (lf 4228358177))) (node (node (lf 5435957261) (lf 1859779) (lf 1022418280818081818) (lf 5435957261)) (node (lf 1417387) (lf 7449927759) (lf 1417387) (lf 1417387)) (node (lf 101716906541208) (lf 14093884496544902529086) (lf 101716906541208) (lf 101716906541208)) (node (lf 113263121064130) (lf 3391869) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 1532059) (lf 1080992019110461640) (lf 1022424879901212728) (lf 1532059)) (node (lf 8707709976289488437388) (lf 9445818464107210014896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4094124085) (lf 3260681) (lf 4094124085) (lf 4094124085)) (node (lf 14698537163) (lf 1490998) (lf 14698537163) (lf 14698537163))) (node (node (lf 1318945) (lf 1941675) (lf 7674701321951836094524) (lf 1318945)) (node (lf 12550840499) (lf 16980549861) (lf 12550840499) (lf 12550840499)) (node (lf 1564735) (lf 3522875) (lf 1564735) (lf 1564735)) (node (lf 8781650092566125265038) (lf 1884262) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 13624369291) (lf 1826911) (lf 1044959917650018318) (lf 13624369291)) (node (lf 7046897705) (lf 16175177901) (lf 7046897705) (lf 7046897705)) (node (lf 1499191) (lf 2056379) (lf 1499191) (lf 1499191)) (node (lf 13356277955) (lf 3482023) (lf 13356277955) (lf 13356277955))) (node (node (lf 1543675923) (lf 13134568224772871192612) (lf 1022421579755667488) (lf 1543675923)) (node (lf 1400995) (lf 1974511) (lf 1400995) (lf 1400995)) (node (lf 33539064422427) (lf 9445881521099734106302) (lf 33539064422427) (lf 33539064422427)) (node (lf 14027399365) (lf 3506557) (lf 14027399365) (lf 14027399365))) (node (node (lf 14832378011) (lf 909421) (lf 1022424880303865918) (lf 14832378011)) (node (lf 1071961176731369638) (lf 1666398940256026674) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 68723570860085) (lf 3277077) (lf 68723570860085) (lf 68723570860085)) (node (lf 8043708269824413548682) (lf 125356808634426) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 8338730055520019054755) (lf 1859787) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12282388643) (lf 8523800679) (lf 12282388643) (lf 12282388643)) (node (lf 69823216705591) (lf 3359067) (lf 69823216705591) (lf 69823216705591)) (node (lf 1080978823360118928) (lf 126459138850916) (lf 1080978823360118928) (lf 1080978823360118928))))) (node (node (node (node (lf 1597603) (lf 778311) (lf 1022398488668962828) (lf 1597603)) (node (lf 125906229502117) (lf 8389533805) (lf 125906229502117) (lf 125906229502117)) (node (lf 33538930286629) (lf 974903) (lf 33538930286629) (lf 33538930286629)) (node (lf 17114325179) (lf 3457381) (lf 17114325179) (lf 17114325179))) (node (node (lf 11610988683) (lf 14967070927) (lf 1022418280415428628) (lf 11610988683)) (node (lf 12416524453) (lf 16980484269) (lf 12416524453) (lf 12416524453)) (node (lf 9076653869361651826838) (lf 1711436586065690684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778626117) (lf 3473779) (lf 6778626117) (lf 6778626117))) (node (node (lf 12147925139) (lf 108203214782563297027211302) (lf 1022418281489170468) (lf 12147925139)) (node (lf 90673421238059478307651620) (lf 1958095) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 94905178124558541550600218) (lf 17249059056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107537483) (lf 3473791) (lf 6107537483) (lf 6107537483))) (node (node (lf 14832279693) (lf 909387) (lf 7010609509406131847194) (lf 14832279693)) (node (lf 1450033) (lf 2007219) (lf 1450033) (lf 1450033)) (node (lf 12685107381) (lf 3457325) (lf 12685107381) (lf 12685107381)) (node (lf 12249124496039062568972) (lf 131955086458956) (lf 12249124496039062568972) (lf 12249124496039062568972)))) (node (node (node (lf 1384601) (lf 9224371956933029609626) (lf 1022418279878557708) (lf 1384601)) (node (lf 1324114368224616482) (lf 7315693645) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 101716973740197) (lf 1024123) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114325175) (lf 3359083) (lf 17114325175) (lf 17114325175))) (node (node (lf 1140973581) (lf 843875) (lf 1022424877619511318) (lf 1140973581)) (node (lf 15637881001) (lf 8523751535) (lf 15637881001) (lf 15637881001)) (node (lf 101717040857256) (lf 9335178535360133824700) (lf 101717040857256) (lf 101717040857256)) (node (lf 125358017388738) (lf 3187075) (lf 125358017388738) (lf 125358017388738))) (node (node (lf 12416458905) (lf 1908841) (lf 1022421580829409328) (lf 12416458905)) (node (lf 8707709976289488486564) (lf 141303419314385) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9224218816401005428890) (lf 3383707) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698520779) (lf 125355869110316) (lf 14698520779) (lf 14698520779))) (node (node (lf 14966595727) (lf 614443) (lf 7010609516003201613862) (lf 14966595727)) (node (lf 3959857203) (lf 1859763) (lf 3959857203) (lf 3959857203)) (node (lf 139100905971885) (lf 3440955) (lf 139100905971885) (lf 139100905971885)) (node (lf 122609439695047) (lf 125358956118106) (lf 122609439695047) (lf 122609439695047)))) (node (node (node (lf 1006739467) (lf 14832853197) (lf 1022405085873045518) (lf 1006739467)) (node (lf 2751782949) (lf 16175177957) (lf 2751782949) (lf 2751782949)) (node (lf 9002857885867424759972) (lf 2072827) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4094107681) (lf 3375473) (lf 4094107681) (lf 4094107681))) (node (node (lf 3288604689) (lf 1859747) (lf 1022420479841370138) (lf 3288604689)) (node (lf 11611234467) (lf 8523735119) (lf 11611234467) (lf 11611234467)) (node (lf 34638710399027) (lf 14093884496544902398014) (lf 34638710399027) (lf 34638710399027)) (node (lf 13490512069) (lf 3416479) (lf 13490512069) (lf 13490512069))) (node (node (lf 1794203) (lf 1080992019110461608) (lf 1044959920468590648) (lf 1794203)) (node (lf 12819243175) (lf 974947) (lf 12819243175) (lf 12819243175)) (node (lf 4094124077) (lf 3195149) (lf 4094124077) (lf 4094124077)) (node (lf 13893197963) (lf 125356540198966) (lf 13893197963) (lf 13893197963))) (node (node (lf 19327623184) (lf 1958115) (lf 8560145037491505184828) (lf 19327623184)) (node (lf 12148170915) (lf 16980549813) (lf 12148170915) (lf 12148170915)) (node (lf 4228341815) (lf 3506497) (lf 4228341815) (lf 4228341815)) (node (lf 1712209) (lf 1966192) (lf 1712209) (lf 1712209)))) (node (node (node (lf 7453250302387237781643) (lf 6376087631) (lf 1022405086275698708) (lf 7453250302387237781643)) (node (lf 11342766245) (lf 16980484325) (lf 11342766245) (lf 11342766245)) (node (lf 105015777091735) (lf 208915598884972) (lf 105015777091735) (lf 105015777091735)) (node (lf 13624713411) (lf 3506545) (lf 13624713411) (lf 13624713411))) (node (node (lf 1812111379) (lf 9003074085041039229124) (lf 1022424878290599968) (lf 1812111379)) (node (lf 1532075) (lf 17114718439) (lf 1532075) (lf 1532075)) (node (lf 34638576115755) (lf 9445881521099197104318) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638012101) (lf 3359103) (lf 15638012101) (lf 15638012101))) (node (node (lf 14832328853) (lf 893027) (lf 936853182742134846) (lf 14832328853)) (node (lf 1071953479747289230) (lf 2023669) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 68723570860077) (lf 3244321) (lf 68723570860077) (lf 68723570860077)) (node (lf 1679437) (lf 139650460008506) (lf 1679437) (lf 1679437))) (node (node (lf 1351717) (lf 1859755) (lf 1351717) (lf 1351717)) (node (lf 12282388627) (lf 1040503) (lf 12282388627) (lf 12282388627)) (node (lf 12819325111) (lf 3391835) (lf 12819325111) (lf 12819325111)) (node (lf 1080978823225868432) (lf 131956697071716) (lf 1080978823225868432) (lf 1080978823225868432))))) (node (node (node (node (lf 106663500726410) (lf 1558312547588464714) (lf 1022399588180606988) (lf 106663500726410)) (node (lf 810742502202319010) (lf 7584194637) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 33538930286613) (lf 17114783975) (lf 33538930286613) (lf 33538930286613)) (node (lf 17114325179) (lf 3506533) (lf 17114325179) (lf 17114325179))) (node (node (lf 11611021453) (lf 17114587355) (lf 1022420479438716948) (lf 11611021453)) (node (lf 15637749925) (lf 15906480301) (lf 15637749925) (lf 15637749925)) (node (lf 9076653868811560468630) (lf 9445872513900345131196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125907840311491) (lf 3539315) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 12282175639) (lf 9076870068535266394310) (lf 1022420480512458788) (lf 12282175639)) (node (lf 90673421238059478307651596) (lf 13577312605488510992432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9224227824150620029098) (lf 17249042672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107553867) (lf 3506559) (lf 6107553867) (lf 6107553867))) (node (node (lf 846764701211852940) (lf 909355) (lf 7231979445490303877146) (lf 846764701211852940)) (node (lf 7583703085) (lf 2023651) (lf 7583703085) (lf 7583703085)) (node (lf 12685107373) (lf 3506477) (lf 12685107373) (lf 12685107373)) (node (lf 8707854109071898132620) (lf 1687630) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 1646745) (lf 9224362949183415074970) (lf 1022420478901846028) (lf 1646745)) (node (lf 12282290339) (lf 8389501005) (lf 12282290339) (lf 12282290339)) (node (lf 134702859493557) (lf 1040507) (lf 134702859493557) (lf 134702859493557)) (node (lf 2089151) (lf 3457387) (lf 2089151) (lf 2089151))) (node (node (lf 2214731791) (lf 1876195) (lf 1044959918186889238) (lf 2214731791)) (node (lf 1400875) (lf 7584211023) (lf 1400875) (lf 1400875)) (node (lf 101717040857240) (lf 2089087) (lf 101717040857240) (lf 101717040857240)) (node (lf 1630279) (lf 3219847) (lf 1630279) (lf 1630279))) (node (node (lf 1269787) (lf 62129454243941) (lf 1022420481854636088) (lf 1269787)) (node (lf 8707709976289488486540) (lf 141303419314353) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224227823600260169882) (lf 3211529) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13758980235) (lf 1474612) (lf 13758980235) (lf 13758980235))) (node (node (lf 14966546575) (lf 109412288176133264657432618) (lf 7010609525898806263864) (lf 14966546575)) (node (lf 3959873587) (lf 1728691) (lf 3959873587) (lf 3959873587)) (node (lf 16980091061) (lf 3473723) (lf 16980091061) (lf 16980091061)) (node (lf 8191291231262545068174) (lf 131956025983066) (lf 8191291231262545068174) (lf 8191291231262545068174)))) (node (node (node (lf 1812045835) (lf 16980353243) (lf 1022421578547707918) (lf 1812045835)) (node (lf 7046766631) (lf 16980517101) (lf 7046766631) (lf 7046766631)) (node (lf 9002857885867424759956) (lf 2089211) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4094042145) (lf 3441009) (lf 4094042145) (lf 4094042145))) (node (node (lf 14027202705) (lf 57731139018789) (lf 1022418281220735008) (lf 14027202705)) (node (lf 12550774955) (lf 16175194343) (lf 12550774955) (lf 12550774955)) (node (lf 33539064487979) (lf 141304358756543) (lf 33539064487979) (lf 33539064487979)) (node (lf 14027399367) (lf 3441021) (lf 14027399367) (lf 14027399367))) (node (node (lf 14698373275) (lf 1049465172316979368) (lf 1022424880169648188) (lf 14698373275)) (node (lf 12819243151) (lf 974899) (lf 12819243151) (lf 12819243151)) (node (lf 8389107771) (lf 3244301) (lf 8389107771) (lf 8389107771)) (node (lf 14698504387) (lf 119859250413626) (lf 14698504387) (lf 14698504387))) (node (node (lf 2617548835) (lf 1958091) (lf 7674728343549600366652) (lf 2617548835)) (node (lf 12148170899) (lf 16443547829) (lf 12148170899) (lf 12148170899)) (node (lf 8523341883) (lf 3547567) (lf 8523341883) (lf 8523341883)) (node (lf 62127843434573) (lf 2064508) (lf 62127843434573) (lf 62127843434573)))) (node (node (node (lf 1155085) (lf 8523604059) (lf 1022407285298987028) (lf 1155085)) (node (lf 11879653543) (lf 15906676941) (lf 11879653543) (lf 11879653543)) (node (lf 101717107859607) (lf 1711436586065690684) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161584323) (lf 3359091) (lf 14161584323) (lf 14161584323))) (node (node (lf 14161240211) (lf 9003074085041039229092) (lf 1022425977802244128) (lf 14161240211)) (node (lf 12550758563) (lf 1958119) (lf 12550758563) (lf 12550758563)) (node (lf 32439015923739) (lf 9408965512754617893054) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638077641) (lf 3383707) (lf 15638077641) (lf 15638077641))) (node (node (lf 14832328845) (lf 893003) (lf 1044959920871243838) (lf 14832328845)) (node (lf 1071961176731369614) (lf 2056437) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8389107757) (lf 3178789) (lf 8389107757) (lf 8389107757)) (node (lf 44535388872717) (lf 1671244) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 55528894341157) (lf 1663147) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550824099) (lf 8523800631) (lf 12550824099) (lf 12550824099)) (node (lf 12819325111) (lf 3473755) (lf 12819325111) (lf 12819325111)) (node (lf 14698569923) (lf 138553766936676) (lf 14698569923) (lf 14698569923))))))
set_option maxRecDepth 524288 in
private def p10511 : Prog := (q (q (ReplayFast.packedGroup 6 0x224052820308a5022617582ed045e08d41708089022e026408fc041092102660cb819302fa1132049c27d05d60bb41178231046a0b8404f809300f2124408b811f008100d622c844b089e10d42138099006a132c01e8103008602741ad44d3832a109c1018456883f00c400b8020821308bc11a84b6820b04242138105083d04260838109088d012e006804b0261133e267841c8023003c0088132899708bc11a84ca89a308bc11a80a70111133e101843c899b111411b84528997029404444c9824e01c4071435f82e20bbe179832684ff0b04114821284030bdc1af41cb8482029c11e41a7853e069c12040c1854e034205fc0590182016405f814e81830bbc0e540bf84fe02fc0608200898f0bfc2464483839a082a1c9c483093d090e116824286230c441c983a283b30b04114849a839708440ec81ca898b0dcc1e4848c898712341338140818b039c06244938512124a1c8c39107450b2e0fa82ca89830c5c18480f105e112fe0588140858f093407282c6897b0ba408a44bb810a0a8406643bd81ee011408b415b82b60c7a1afc2a1077907260e482c5097507ce15f80da83df07bc0f942bd857a0952046c08d06bd07f601b81fc8663085419844bb854e12b2196c18f0659092618582bf0122092219ec2a5024b0bd41934121824a0ba4090408d867a0232199c31305aa0d841b783c506650b5616a82d9097312341b58140896f028c04444ab860a03bc255404b809604620bec11d009204c207cc0f902f9051e05e8146896b0a3411d417d82fa02f40a744b38122049a258c2f503b50e0618482c3070112be17b82f0895b02cc140423b834a08ea24ac085023105360b280f30299051e0b2814687330bdc1cc44898622122419a4483851e0e421dec085047d0c0e116830306a90e96126823e809b0134098416782ce0e921dbc0850542090212fc25f06210cc60e68330876b0a940b88326875f05540588144829b02f40a643ad85160c421d4c0b7028d0cae18382bd06550cc6153802903cd04be096812f040e0f041328330874f122418f4143863e12a40a143a5816e05321cdc0ad04b108e614682388733021408a439187260c7a1c7c291063d04b60e7834902590cb6161832c870b0a3c188427784320a8c13d4239834a08e20f7c27703dd04b6186812c84030c6410042438602090a1c0c31707010c8e186832286d30a9c24141458626051211cc22b04710cd6187833486b30ea41ac436187360e3a19fc39b07310cf61d6836085b70e9c16d431d874a0b6a137c39104dd07960d2828d03ca007c068807d04750506189814082870c4c0a14311861a0c72104c311041108ee115823a86770c5c1c2410186360402110c2b50441051e18d814686730c5c19d432d862e0cf2195c3170671095618b833e84270c5c12a420d863208320a7c31b029d084618c821084170c64105420f8426083a194c315065101ee11a807a847f08bc11f424984620922123c231048d052e18d814a829b0c6c0a64161861a0582120c22f04810c9e18a832c84f70c5419541db862a0c9a00ec2f10082000e13e827b003a1242000c0030002076a1a9c30d06a50d361a6836887570a2c18fc30d063d0d961cd83648747071c1034321861a0c821a9c31f06a60ef21d0c30d092a0c7a0fdc0b102aa12920bfc1fb05b500260bf8008870b0ae419d438387360e121a8c3a906a200221bbc38307560eda1a7c3b507420b6a0bfc17f069d0d561d583a305b505fe1d78354825b05fc103410182ce04b207fc10101fe00fa0c2c317058606121b9c37706e512ae189832489030c4c0bd8480877b0ef41b48333861e0ccc16b8140895307e41d844a7858e039406d44a5862605d42404487845a121a121c1b104850ece02980bd0636060c0a5409d813a00221a6c34d06c50e3e1c7826e83970c6c17780ff0202072c108434986920eca251c1f70591128605e8280893f071410341f1805607c20a4c05302910efe1538029019d0dee1df837a893b0bf4198417f84be0c720a4c31b01f205fc0a4449b8636061c19f44998636060c0a744978636061c161833e83ab0dec1a68395059107460ea81d1000d1256244838d861e0bec1588332848b08b41224185830a0cea1c0c18b06750df61a6838d04dd0d2e1a58380839f0ed41be41cb83ae001a01fc1cf0396001a00dc01b034600fc003449381ce0b1a248c233046a001a110c2fd04420cc21dcc3b906f30e6c1bc448f855a12361878332891708bc179829d047d12261a983bc890f06c4122448584de0dfc1cd838e890700a4068448181de0502198c30f06610e4e1bd8353877e0ec204ec39306a501e604e80790111051e079814684970c2c12540138096004a04fc09f013a033223fc0b3054e0734140439f813a01e4049436d862a0a741798326837f06fc009432586da0c941d8834d06d20e7c0a0826b05b50db612e826105b605040fdc3a307560db20fcc3bf06d1002e0fc800b03f508061008210847b08bc11e447d80fa0394062420f862a0a8c0e6832d05c6083a0b0c29102c20c7a1b5c3c1076a0daa23dc1bd04b104be187837b06fa0d341a483b107820c7412d8330825b02dc0a5400d825e003409642078622081a23cc3bf07790c8e148815f064508060ff8201000d092e11882bf0122092a12ac309067d094e129801104a9) (q (ReplayFast.packedGroup 6 0x402016c2b704a200b411e405980b202e20a2c2b5091901ce18780728093086c024412f843e04ba086c1710219050e18c82bb08fd01ce03982db06aa0dcc1e184c280e709ac039413385761282098c29102be022204dc2bb01350426113810882470c240c6833a80930154024410d81d2043208fc2f3074900760c7822900390476059836882330a9400184ac822f07d40f74067831e08a403341138436081a032c2c300c903260ce80c880af015c0a640fd84a2092207bc47d047d02de05b80e9077d03660ab830d02ea03bc1828324819705940a440bb843a0e8a042c18101b101960c78254806f07dc01b403183a602ea013c31301de07ec182817e80270624065400f82d60bdc0328201010a03dc1cc800f037a00c40138012800f03f400341118122048a01cc2a30071043605983be820f063c052402581e20bdc042802481070114068404b873e012c04140d3838a034a068c22f05420194068810682170b0c084c18b042504160cf8104820f01941008105837a06a207bc2f7092903d60c1814681a7121406940e185260d8206cc1630751035e15784a281ab0e0c1bc81e481a7071410440d1833a0a02067c09103e5032e18584b28193072c12c823c804b08fc12081bd08f60e6c01240878482072c04340c180a603e205dc2c503e102e605e8498816b124c1be839481070b7425e407b81e2020c05d808f00f502b61d583b103f211e41458143028a0b5c133848c815707fc0eb820a8153073401482a703d1029e02980f302cd0296095817508dd028e03f80b10189028615f824901220934253409d82ae0c7c1d881f902ee0bfc25282670111026e059829b050102661258249037206ca04bc2a7018212dc067409380aa0842044c3a7091901d60768159097d0086116802080bf0a1402f406185fe0182022c16b008901ce13182d480a30a5c028402f845e00ba02ec29f00b900e60b7803880df0a741af406d8566090a035c18d04fd019e18382bc80cb0bdc1db4063858a00ac071406182f61314240405f874e131a02ec21906bd016e1a0836c80a305c41a0827a809b05c413d404585ee02141b481a7017202d400380f7008a0462024c1cd042a0832021c16d096100b601682468083096c13084b8801302ac004403d8586063c19c403b81ea03dc0e840398432049201bc1c303c500d6070827901b100ce14e82ee8063032c13980d2805f03c4257402d833606d40d440258142048a011c113021a0bc2010c34f0712091200ec2c104a9005e0b6833c802b067c0d6400f815a029411f4009806e06fa001c2a505c205c40ed832704fa08bc11980c3043206b40048003001e10f400a805d00ca10c40678409002e00740108441005a0b440fe800b082a06dc0f5843f040a110a00ec1df0066008a00ac00f02e2002411782a505c20c9c10c8233035a133a007c2a505c205c4193827d03b60b9c13a82eb05da0c5402d806300c2034406780a30212003c08b400380120a941708171064e09f40ed82e704ea0bac176831506ae0d6400a801d01a2033c0518109004a016c030800f00050096081843100ba107402880430072124200ec05f00c610c200ac35706b2002415282e102e20c9c00a8063004a019421c841d007a007421b810700850076027827d003a132c02080cc803b107401e835706b2040c0214015802a013c00482a505c205c4193827d03b60b9c13a82eb05da0c5406880cf0812000c0518061001d005602782a505c205c413e81db05ce09d417582ed062a007c06880cf01460424001811100ce003e02680e903120d1412a806b00da0072001c2a504fa05c406780d102120b841768009064e045c1de8061086e10e40c8843b01ae000a004c22f054a0b840b883270432085c13e81db0462030c0078035009203440518109002a0174088802f08b210d4207844f0062107c04d8008805f064c0618171001e08c411782a505c2076c01a827d009203440518109064e086410b801500ba0444017819508a900be0ca840d08661144018801701aa00842248357012e0d4200ac103046208bc01a8073046606b417682e10186019c08b804f012603a41a2809d002a064c20880d5013200bc06b8402802b0d1400a803b032610a201dc03101aa108404b835106ba01d200ac04f01ca08bc11981ad002a0d5c1ac80430076064c044845b02fa10b200ac031009e03941178233035a008400a819300de022406b841880df0b9c13a825500de105a04ec2e704ea104c230842b00620274011802103be0054231841b001607ac06b8254813b0d5c1ac80430076064c217817d08bd0266202840b012e02741ad8043032600ec208817d080d024e118822f006a116420780e9045e08cc0d6845701ca0226044822f04620fec1f683e107fa0aac0e2820903be07840ea4089846206941f2824f07c50126118822f054a0b840b881db001e00d41938219046606b4176805f004a01940648119009201040448105032a116422b8093046e111a049c22f07a10226117844f08aa1114266810b07a1012621382e105da046402081950849010617582ed015204cc024811e806b0b3c129400f845e0a941708171064e086411981ad04fa09d417582ed0462033c066805f004a0194049803509a2029c08b8257001e12440988041023a036a01ac4d3006a02240cb84228113) (ReplayFast.packedGroup 6 0x14c1f382c30232068c04c83f3004a01b412783f0801f00441fa800f05060a1c032400f82da006400883f5073a0dc401a83d9001e05040578267031606a405083f107e6094c1278474801f058c15280f100220fd41ce803507b20c4c0bf803907d60f7c0e2818d00d60f9c00582af01ae07dc072819708ba003c234826f07e20054085806902760694233401980220fd41b8803507b20c4c16c80ed01de0f3c1e98059003204d409b8139005a0fe400d83f7075e0f2c0bf803907d60f7c06982a9055e0aac085811907ce0fcc0f6824a803700d41ec8157003300d41ec801b027a004402c80ef07a60b641fa831300b60fe4184805307ce017c157801907d5016e00d803502ee0f6202cc3f505120a141418287079601941fb401b80220fd41dd802d07f201641fb801b00b60a241418287079601961f8805d07bd006e01a83d901de0f4c07683cf016204fc1e582c30316058c0b6811900f6006c232405b805a0fe41dd801107ea01641fb803507b203bc1e982d906260b0c02d83cb0232070413782af00d60f9a02dc3bb00220fd402c83f7006a0f6407683cf004603ac1ba836701ce03140cc807d025205bc08a4059850a0c7a02bc03907bd00b616b801107ea0f1c2474011807e0fdc008829b078e00d41ec802d02a60f3c0ce817f06820fac1fc821f000d00b601f83f7002205c414d83c706e20e1c01a83d9016603a408680cd07be01f425a83f100b602541fc83cf02ee00b407684c2807f0eec01a81b507b100c61e7809507560fc2008c3cb00220f2c1b8803507b207ec1e983bb07020fe40bb8075079e0c8c1fb82970339002600483ea80230dc401a83d903f60f4c1e383bb00220fe41a080fb07ed00660e3826e802300d41ec817705fa00f41c6848d07e60ad412483e7059a087c01883ea800f00d41ec817700790006184831707e608bc161818b0702042c05982810002038c0408019004a0d1c1798071024e0484003801101910006161822f062e02cc140808b011e00fc03583e705660c041f583e70002121c1c4812d00ba0fda01fc301006a0f64189803f03a203441f383cf056606c4076802080a700d41ec8175009f01ac1e9403580a604041e580bd030602e40a582e901e60f3c01a816907ee0d0c1a38161017e019407f83b107d6086c1ef837b093d00d602980f907a602e407983cf025600340c1803508e1011e01c83ce80830e9c01ec2fd066900d606083b302a202f40b983d302f20fe405f82c307d605a402983f7029e0524174821b072606141ef80ff068d00b617c82fb005a0fca009c30706060fca004c091031200ac0188013006a011c004403782ae05dc0444023804601dc02c8036804700f401180f507ad00f6011805707b100de01e802301ea0f72011c02300ee00f41fc805907d5008e03b8157007a008c145803705c60b841fc8177013a0e8405683d307e6013c124824d00820f7c0e6814304220f2c10d815d05ae122201ec2dd007a0fac02fc22700c900f6042803d004601dc14582dd07b2017c24b4085807a01dc011828b02ae0b741c8821b00c9017e10d8310807b0f9c16e801c806f00dc02f8085007a0fbc156802300ee0eb41d8809388f20bf4246408582e600dc02f803d02ee021201bc0370136086c17183e703a6024a01bc09b00ee086c1fa82e3004600dc0c983de81370bd41fb8023075a00f41fa82ad076211e424e4085828e0f5a01bc283034a00dc1c2405f80be01de17a83f680bf00f402cc2fd025d00de1dc8036808308e41bb831e807b0fe417a82dd068e00f2011c2f70046100402c83d500820ec41bd810b043601ac11383e907460fb2020c2f70046100402c83d5035e0c8c0d983cd02ae02141ed402385ee008c1ed805901960f52011c2f702ee06bc0ab805907aa0b8416f818900460bec158838d074204c402083c1050a0a3c1e6818107fa0f8404d81cd07d9008e17b810305c60b8416f82dd07f60444048810f004611b403b846a80b30bdc0d781b700b2057c05383cc80b30bdc16e81b700b206cc1d8837b05ea017c15c80bf03b2126c1f683e904360e8a02fc347030901660db82f7035e10040bc805f07fa01641d8838502ca0c8c1f080b70799016617f8179036e0bdc172837b08f21234132805907da082402780b8836f0bdc0d780d907b506d60ab832082230b9416e811083670c840d7c2f705ea0ffa0cac1d30446082a0c3c0e701ad05ae03e848a8267015410740ff853202e417680ff026503de14a819504a203da04ac0b301d205ac25d4077812a01da099c31b026502fe0c380be828b0bf40a24119862a0462018c22500610136152804c81af0a1c06b41a984020b1c25d41a785ea0ca206ec31301620a241b04043854a010a046c2c501b9020605982bb01d2036a03bc077011a020206ec02b01b9045e0d78117059106061a4818102720c82020c0410111065615b819480bf0ab402f402d852e0bcc016419f80aa05ea0cac29503290576058815d01f612a40a040e18386038205fc227017d04960b78124833b0bd40b781da832b09441694193842a120a0c8c0ed00e506060e7834904be0822054c215015103ee0ae838e800f03ec00341638006058a0bfc217002d05f6113832c82f7074c112820c82cf0ad40e1833282c70bd4260414d844e042a0a4c14f05d20952080c0530306))) (q (q (ReplayFast.packedGroup 5 0xc1c00980df01160a1c1f9839701ca045c0104023806a0f640a98046802f005c00dc3e7003300041a580ba802f08a41964011806a0f640088269038e0f9c013804e802300d41ec80c3001e0fdc18a8019002e0d0400d83f506de07ec1e9830900d60044115822d07e20fcc1798099049600140d0819b005e021a008c289006a0f640588313002202d41f8824d049e09241f94017806a0f640588313002e0fd4144802306c20dbc0fd838107a5008e000834b045a0fcc089832a802f00d41ec81550162003c1fb8017024608ac116825d07a60fc41f981fb05e60d3407b401b867e0d9401a83d902aa02c41a083f5051203740628493045601f4126848b07e1005e00783f7068200d400b83d88033098c00783f7006a0f6400a83f50682005e091802707a5004618980b102aa004200ac2af05560f9c03383f280230df405a8363049a05ac062400f801200d41ec815700020d2c01a83d901760f9c029806b09560f4a006c19f07cd0026004828f05160a441ef83f10796003402283ce801b00d41ec800904c2096c1fc815700c20f4c0bb828b07e200341fa80ed00e60bec07e83f2801300d41ec815707f200d41ec8177006a0f640078011079600241e980ef02b900261fc800f056a0f9c15883f3006a0f6412482fd008201cc10f80eb001100461fc82b107e60ad41f3800d07ea00d41ec80e901660234048809d07a5003e00683f507f200d41ec8353001e0ec404983f8801f00d41ec80b10796056c018400d850a0fe4156803507b20bf401b4001800200fc1fb4001800200441a2800107f2006401a83d906260034057826b04da02c41e582a502e209dc1b683df07e2035417e831c801b00041fc801906e200d41ec81770282054c0aa83cf00860f2a000c371006a0f6400783cf02a6063c00083d3001a07ec05281710795000601a83d9001e0f3c0c7800107be0a8c161815300220fd41ce83670612042c03583e7055e00541e580b105120314051849300fa047c1f84015843202cc0b8811d00ba0ed403c82e50991000600782c300220fd41ce801507a6042c0c5821b00d604241f3818701ae0f2c07282a5016605c406780db019a000403c401586e200d41ec800f079e07ec1e5811b001a054c0b88106801f0b0c1b8803507b2003c1e981fb07960464059816d054a008c0c7801507ce0074031803b060e027c025401586e200d41ec81fb079604640e080b3002e005410b83ea802b00d41ec81fb079605b4152831501760dfc01c808307be03541f8400f803200441fa839d06e200d41ec800f079602c40aa814100a60f9c0c38056801f0c2400883f507160a940b1800f02e6) (ReplayFast.packedGroup 4 0x39c06280c700fa007c24581e7049a0b2a007c00107d6012401e400780160f7c00083eb000600d41ec800f079601d4144837307ea0f241a083f90092001a007c00b07be00041f581710265002e00083eb042e00340058293051a0f2c03783f0801b00041f5803507b205d40bb83d3029a0fe2005c03507b203b400683cb02a600041f5821700de0fc40d283b505c605c40ee800300220f9c00783f900a20fd400581f708e611dc19b80ab0359003e01a800f07b1004600083eb006a0f640ca83f9001f0bf4039400d83ba00041f58217000600d41ec80b100ea05641b7838306ca0cfc00783f105e60a7400683f906820fd40c380c507ce01f40ca848b020a0902006c00107d600d41ec81670019003e03f823a800700041f58003079e003c1fb821702de069a007c009000205f41f5400380020fac001817d07f1000e00083eb00aa00d41ec832f02ee00241fb8217009a05ec1e583e700ea0dac0a2400180060fe400783f700020d2c01a83d905fa087c0bb849f07be008c01c8191079d000e00c83e7001e0fdc00182a307be071414e83f104560a5c1fa82a5079600d41ec806b002a0f4c06e836f03f5000e00d82c1001e0fdc00b834107ea00441e58003062a00d41ec831300d608a400a83d301de072400e802b0166063c03183df05f2)) (q (ReplayFast.packedGroup 2 0x2c41f883f5045601540bd820d07ce089c15780e107f20f141104005801a002c1ef810300020fac10b8007079605c403780a9066200a40dd81ab000a02cc04b4007800e002c1ef8003006a0f6403a815906de0dcc1b2833f0792003c1fc834107ea004405183f0802300d41ec80b100020fac0e682a3042e) (ReplayFast.packedGroup 1 0x1800507ee002400083eb006a0f641a380d9057204241e9400580020fac01a83d90626085c00283cf02fe00e40b7812507960f7c0198271052e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10511 : (runProg 5 (evenMask 217) (s10511,get4 s10511 0) p10511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  intro h15 h32 h42 h43 h44 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u44 (R u43 (R u42 Z2243 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2244 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2245 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2246 42) 43) 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4661 u48 48) u60 60) u112 112) u124 124)
  have u66 := (R (R (R (R Z4662 u48 48) u60 60) u112 112) u124 124)
  have u3 := (R (R (R (R Z4663 u48 48) u60 60) u112 112) u124 124)
  have u67 := (R (R (R (R Z4664 u48 48) u60 60) u112 112) u124 124)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s10511 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u121 Z2128 121),(R (R Z5861 u60 60) u124 124),(R u65 Z28 65)⟩,⟨(R Z888 u2 2),(R u117 Z2752 117),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u121 Z1280 121),(R u57 (R u43 Z3013 43) 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1592,Z3739,Z1592,Z1592⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),(R u43 Z2418 43),Z6118,(R (R Z249 u2 2) u14 14)⟩,⟨(R u68 Z1006 68),(R u117 Z2786 117),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1388,(R (R (R Z3181 u46 46) u58 58) u64 64),Z1388,Z1388⟩,⟨(R u65 Z1700 65),Z3835,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨Z436,Z2611,Z6326,Z436⟩,⟨(R u117 Z1069 117),(R u117 Z2846 117),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1469,Z3292,Z1469,Z1469⟩,⟨Z1871,Z3882,Z1871,Z1871⟩⟩,⟨⟨(R u78 Z691 78),(R u53 Z2725 53),Z6622,(R u78 Z691 78)⟩,⟨(R u87 Z1180 87),(R u121 Z2932 121),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1518,Z3498,Z1518,Z1518⟩,⟨Z1943,(R (R Z5695 u60 60) u124 124),Z1943,Z1943⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u12 12) u36 36),(R (R Z2320 u41 41) u46 46),Z5970,(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u12 12) u36 36)⟩,⟨(R Z914 u66 66),(R u53 Z2757 53),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1302,(R u121 Z3038 121),Z1302,Z1302⟩,⟨(R u87 (R u79 Z1596 79) 87),Z3786,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩⟩,⟨⟨(R u78 Z274 78),(R u79 Z2447 79),Z6134,(R u78 Z274 78)⟩,⟨(R u68 Z1013 68),Z2806,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1394,Z3207,Z1394,Z1394⟩,⟨(R (R Z1760 u66 66) u106 106),Z3854,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩⟩,⟨⟨(R u68 Z580 68),Z2661,Z6406,(R u68 Z580 68)⟩,⟨Z1114,(R Z2883 u64 64),Z1114,Z1114⟩,⟨Z1496,Z3331,Z1496,Z1496⟩,⟨(R u117 Z1900 117),Z3886,(R u117 Z1900 117),(R u117 Z1900 117)⟩⟩,⟨⟨(R u79 Z735 79),(R u53 Z2731 53),Z7455,(R u79 Z735 79)⟩,⟨(R u87 Z1212 87),(R u121 Z2938 121),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u78 Z1536 78),Z3589,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z1975,(R (R Z5740 u60 60) u124 124),Z1975,Z1975⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z2347,Z5994,(R u68 Z173 68)⟩,⟨(R u87 Z961 87),(R u53 Z2762 53),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1328,(R u57 (R u53 Z3122 53) 57),Z1328,Z1328⟩,⟨(R u32 Z1607 32),Z3808,(R u32 Z1607 32),(R u32 Z1607 32)⟩⟩,⟨⟨(R u4 Z345 4),(R u121 (R u117 Z2544 117) 121),Z6234,(R u4 Z345 4)⟩,⟨(R u53 Z1032 53),(R u53 Z2817 53),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z3232 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u43 Z1782 43),Z3873,(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z2693,Z6498,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1127,Z2905,Z1127,Z1127⟩,⟨Z1500,Z3353,Z1500,Z1500⟩,⟨(R u117 Z1909 117),(R (R Z5405 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩⟩,⟨⟨(R u79 Z749 79),(R u117 Z2740 117),(R Z7704 u64 64),(R u79 Z749 79)⟩,⟨(R u121 Z1265 121),(R u121 Z2945 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u78 Z1546 78),Z3595,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2027,(R (R (R (R Z5840 u48 48) u60 60) u112 112) u124 124),Z2027,Z2027⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R u78 Z2394 78),Z6070,(R u65 Z214 65)⟩,⟨(R u4 Z989 4),(R u117 Z2782 117),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1339,(R u121 (R u117 Z3148 117) 121),Z1339,Z1339⟩,⟨(R (R u32 Z1628 32) u64 64),Z3829,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩⟩,⟨⟨Z387,(R Z2581 u58 58),Z6310,Z387⟩,⟨(R u117 Z1059 117),(R u117 Z2834 117),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1453,Z3258,Z1453,Z1453⟩,⟨(R u68 Z1854 68),Z3877,(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩,⟨⟨(R u79 Z641 79),(R Z2717 u124 124),Z6562,(R u79 Z641 79)⟩,⟨(R u87 Z1176 87),(R u57 Z2927 57),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1505,Z3415,Z1505,Z1505⟩,⟨(R u117 Z1917 117),(R (R (R (R Z5569 u48 48) u60 60) u112 112) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩⟩,⟨⟨(R u65 Z840 65),(R u117 Z2745 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1274 121),Z2999,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u32 Z1560 32),Z3675,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2077 u112 112),(R (R (R (R Z5851 u48 48) u60 60) u112 112) u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u44 (R u42 Z2151 42) 44),Z5954,(R u65 Z32 65)⟩,⟨Z895,(R u53 Z2754 53),Z895,Z895⟩,⟨Z1288,(R u57 Z3014 57),Z1288,Z1288⟩,⟨(R u87 (R u79 Z1593 79) 87),Z3778,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),Z2441,Z6122,(R (R Z254 u2 2) u14 14)⟩,⟨(R u68 Z1008 68),(R u117 Z2787 117),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1389,(R (R Z3182 u46 46) u64 64),Z1389,Z1389⟩,⟨(R u65 Z1703 65),Z3837,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z2634,Z6338,(R (R (R Z461 u2 2) u12 12) u14 14)⟩,⟨Z1076,(R u117 (R u87 Z2847 87) 117),Z1076,Z1076⟩,⟨Z1470,(R (R (R Z3313 u96 96) u112 112) u124 124),Z1470,Z1470⟩,⟨(R u53 Z1874 53),Z3883,(R u53 Z1874 53),(R u53 Z1874 53)⟩⟩,⟨⟨(R u78 Z693 78),(R u53 Z2726 53),Z6666,(R u78 Z693 78)⟩,⟨(R u87 Z1181 87),(R u121 Z2933 121),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1531,Z3527,Z1531,Z1531⟩,⟨(R Z1945 u46 46),(R (R Z5699 u60 60) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z2342,Z5978,(R u68 Z170 68)⟩,⟨Z917,(R u53 Z2758 53),Z917,Z917⟩,⟨Z1305,(R u121 Z3040 121),Z1305,Z1305⟩,⟨(R u87 Z1597 87),Z3791,(R u87 Z1597 87),(R u87 Z1597 87)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R u57 (R u53 Z2512 53) 57),Z6162,(R u87 (R u79 Z327 79) 87)⟩,⟨(R u68 Z1015 68),(R u53 Z2807 53),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u32 Z1395 32),Z3208,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z1762 u66 66) u106 106),Z3861,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩⟩,⟨⟨(R u68 Z586 68),Z2665,Z6454,(R u68 Z586 68)⟩,⟨Z1123,(R Z2885 u64 64),Z1123,Z1123⟩,⟨Z1497,Z3337,Z1497,Z1497⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5175 u48 48) u60 60) u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩⟩,⟨⟨(R u79 Z738 79),(R u53 Z2732 53),Z7522,(R u79 Z738 79)⟩,⟨Z1235,(R u121 Z2942 121),Z1235,Z1235⟩,⟨(R u78 Z1543 78),Z3591,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2012,(R (R (R (R Z5820 u48 48) u60 60) u112 112) u124 124),Z2012,Z2012⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z2382,Z6022,(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z967 u67 67),(R u53 Z2763 53),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1329,(R u57 (R u53 Z3123 53) 57),Z1329,Z1329⟩,⟨(R u32 Z1609 32),Z3823,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨(R u4 Z347 4),(R u121 (R u117 Z2550 117) 121),Z6250,(R u4 Z347 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u53 Z2818 53),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z3233 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z1813 u67 67) u107 107),Z3874,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z2713 u124 124),Z6502,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1128,Z2907,Z1128,Z1128⟩,⟨(R u32 Z1501 32),Z3355,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u117 Z1911 117),(R (R (R (R Z5491 u48 48) u60 60) u112 112) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩⟩,⟨⟨Z758,(R u117 Z2741 117),Z7735,Z758⟩,⟨(R u121 Z1268 121),(R u121 Z2977 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1553,Z3596,Z1553,Z1553⟩,⟨Z2028,(R (R (R (R Z5844 u48 48) u60 60) u112 112) u124 124),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z2401,Z6094,(R u65 Z219 65)⟩,⟨(R u4 Z990 4),(R u117 Z2783 117),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1341,(R u121 (R u117 Z3149 117) 121),Z1341,Z1341⟩,⟨(R u65 Z1689 65),Z3830,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2585 u58 58),Z6314,(R u1 Z389 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1455,Z3259,Z1455,Z1455⟩,⟨(R u68 Z1857 68),Z3878,(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩,⟨⟨(R u78 Z682 78),(R u53 Z2721 53),Z6570,(R u78 Z682 78)⟩,⟨(R u87 Z1177 87),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1507,Z3417,Z1507,Z1507⟩,⟨Z1919,(R (R Z5574 u60 60) u124 124),Z1919,Z1919⟩⟩,⟨⟨Z859,(R u117 Z2747 117),Z859,Z859⟩,⟨(R u121 Z1276 121),(R u57 Z3010 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1566,Z3733,Z1566,Z1566⟩,⟨(R Z2080 u112 112),(R (R Z5854 u60 60) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u44 (R u43 Z2194 43) 44),Z5958,(R u65 Z33 65)⟩,⟨Z908,(R u53 Z2755 53),Z908,Z908⟩,⟨Z1299,(R u57 (R u43 Z3015 43) 57),Z1299,Z1299⟩,⟨(R u87 Z1594 87),Z3780,(R u87 Z1594 87),(R u87 Z1594 87)⟩⟩,⟨⟨(R u78 Z262 78),(R u79 Z2442 79),Z6126,(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),(R u117 Z2788 117),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1392,(R (R Z3183 u46 46) u58 58),Z1392,Z1392⟩,⟨(R u42 Z1729 42),Z3839,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨(R u78 Z472 78),Z2639,Z6358,(R u78 Z472 78)⟩,⟨Z1098,(R u117 (R u87 Z2848 87) 117),Z1098,Z1098⟩,⟨Z1471,(R (R (R Z3315 u96 96) u112 112) u124 124),Z1471,Z1471⟩,⟨(R u53 Z1879 53),Z3884,(R u53 Z1879 53),(R u53 Z1879 53)⟩⟩,⟨⟨(R u78 Z696 78),(R u53 Z2728 53),Z7353,(R u78 Z696 78)⟩,⟨Z1182,(R u121 Z2934 121),Z1182,Z1182⟩,⟨(R u78 Z1532 78),Z3531,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z1949 u46 46),(R (R Z5702 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z2345,Z5986,(R u68 Z171 68)⟩,⟨(R (R Z940 u3 3) u23 23),(R u53 Z2759 53),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1316,(R u57 (R u53 Z3110 53) 57),Z1316,Z1316⟩,⟨(R u79 Z1598 79),Z3801,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u4 Z335 4),(R u57 (R u53 Z2518 53) 57),Z6202,(R u4 Z335 4)⟩,⟨(R u68 Z1016 68),(R u53 Z2808 53),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3209,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z1763 u66 66) u106 106),Z3866,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩⟩,⟨⟨(R u68 Z589 68),Z2666,Z6458,(R u68 Z589 68)⟩,⟨Z1124,Z2902,Z1124,Z1124⟩,⟨Z1498,Z3341,Z1498,Z1498⟩,⟨(R u117 Z1905 117),(R (R Z5180 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨(R u79 Z740 79),(R u53 Z2735 53),Z7588,(R u79 Z740 79)⟩,⟨(R u57 Z1242 57),(R u121 Z2943 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1544,Z3593,Z1544,Z1544⟩,⟨Z2014,(R (R Z5825 u60 60) u124 124),Z2014,Z2014⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R u78 Z2383 78),Z6042,(R u1 Z176 1)⟩,⟨(R u4 Z973 4),(R u117 Z2780 117),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1336,(R u121 (R u117 Z3136 117) 121),Z1336,Z1336⟩,⟨(R u32 Z1618 32),Z3826,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨(R u4 Z351 4),(R u121 (R u117 Z2551 117) 121),Z6254,(R u4 Z351 4)⟩,⟨(R u117 Z1056 117),(R u53 Z2820 53),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1448,(R Z3234 u64 64),Z1448,Z1448⟩,⟨(R u68 Z1848 68),Z3875,(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z2714 u124 124),Z6526,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u87 Z1160 87),(R u57 Z2920 57),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u32 Z1502 32),Z3373,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u117 Z1913 117),(R (R Z5496 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩⟩,⟨⟨(R (R (R (R Z780 u12 12) u14 14) u15 15) u48 48),(R u117 Z2742 117),Z7739,(R (R (R (R Z780 u12 12) u14 14) u15 15) u48 48)⟩,⟨(R u121 Z1270 121),(R u121 Z2979 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u32 Z1554 32),Z3618,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2030,(R (R (R (R Z5847 u48 48) u60 60) u112 112) u124 124),Z2030,Z2030⟩⟩⟩,⟨⟨⟨Z225,(R u43 Z2412 43),Z6110,Z225⟩,⟨(R u68 Z999 68),(R u117 Z2784 117),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1373,(R (R (R Z3179 u46 46) u58 58) u64 64),Z1373,Z1373⟩,⟨(R u65 Z1692 65),Z3831,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u1 Z392 1),Z2607,Z6318,(R u1 Z392 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R u117 Z2843 117),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1458,Z3261,Z1458,Z1458⟩,⟨(R u68 Z1860 68),Z3880,(R u68 Z1860 68),(R u68 Z1860 68)⟩⟩,⟨⟨(R u78 Z685 78),(R u53 Z2722 53),Z6577,(R u78 Z685 78)⟩,⟨(R u87 Z1178 87),(R u121 Z2930 121),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1509,Z3471,Z1509,Z1509⟩,⟨Z1924,(R (R Z5585 u60 60) u124 124),Z1924,Z1924⟩⟩,⟨⟨Z864,(R u117 Z2748 117),Z864,Z864⟩,⟨(R u121 Z1277 121),(R u57 (R u43 Z3011 43) 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u87 Z1590 87),Z3735,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2082 u112 112),(R (R Z5857 u60 60) u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z2316 u41 41) u46 46),Z5962,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z911 u66 66),(R u53 Z2756 53),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1300,(R u121 Z3036 121),Z1300,Z1300⟩,⟨(R u79 Z1595 79),Z3782,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u78 Z268 78),(R u79 Z2443 79),Z6130,(R u78 Z268 78)⟩,⟨(R u68 Z1012 68),(R u117 Z2789 117),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1393,Z3206,Z1393,Z1393⟩,⟨Z1744,Z3841,Z1744,Z1744⟩⟩,⟨⟨(R u79 Z525 79),Z2660,Z6362,(R u79 Z525 79)⟩,⟨Z1100,(R Z2881 u64 64),Z1100,Z1100⟩,⟨Z1495,(R (R (R Z3316 u96 96) u112 112) u124 124),Z1495,Z1495⟩,⟨(R u53 Z1885 53),Z3885,(R u53 Z1885 53),(R u53 Z1885 53)⟩⟩,⟨⟨(R u78 Z699 78),(R u53 Z2729 53),Z7362,(R u78 Z699 78)⟩,⟨(R u32 Z1197 32),(R u121 Z2936 121),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u78 Z1534 78),Z3533,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z1974,(R (R (R (R Z5735 u48 48) u60 60) u112 112) u124 124),Z1974,Z1974⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z2346,Z5990,(R u68 Z172 68)⟩,⟨(R u87 Z954 87),(R u53 Z2761 53),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1327,(R u57 (R u53 Z3116 53) 57),Z1327,Z1327⟩,⟨(R u87 (R u79 Z1599 79) 87),Z3806,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩⟩,⟨⟨(R u4 Z339 4),(R u121 (R u117 Z2538 117) 121),Z6226,(R u4 Z339 4)⟩,⟨Z1023,(R u53 Z2809 53),Z1023,Z1023⟩,⟨(R (R Z1443 u96 96) u124 124),Z3211,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z1765,Z3868,Z1765,Z1765⟩⟩,⟨⟨Z599,Z2667,Z6494,Z599⟩,⟨Z1126,Z2903,Z1126,Z1126⟩,⟨Z1499,Z3352,Z1499,Z1499⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5400 u48 48) u60 60) u112 112) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩⟩,⟨⟨(R u79 Z746 79),(R u53 Z2736 53),Z7688,(R u79 Z746 79)⟩,⟨(R u57 Z1248 57),(R u121 Z2944 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u78 Z1545 78),Z3594,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2025,(R (R Z5832 u60 60) u124 124),Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R u78 Z2384 78),Z6066,(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R u117 Z2781 117),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1337,(R u121 (R u117 Z3142 117) 121),Z1337,Z1337⟩,⟨(R u32 Z1620 32),Z3828,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u68 Z379 68),Z2576,Z6306,(R u68 Z379 68)⟩,⟨(R u117 Z1058 117),(R u117 Z2833 117),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1452,Z3247,Z1452,Z1452⟩,⟨(R u68 Z1851 68),Z3876,(R u68 Z1851 68),(R u68 Z1851 68)⟩⟩,⟨⟨(R u78 Z635 78),(R Z2716 u124 124),Z6538,(R u78 Z635 78)⟩,⟨(R u87 Z1163 87),(R u57 Z2922 57),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u32 Z1504 32),Z3375,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z1914 117),(R (R Z5563 u60 60) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u1 Z814 1),(R u117 Z2744 117),Z7742,(R u1 Z814 1)⟩,⟨(R u121 Z1271 121),(R u121 Z2981 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u32 Z1557 32),Z3620,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2033,(R (R (R (R Z5850 u48 48) u60 60) u112 112) u124 124),Z2033,Z2033⟩⟩⟩,⟨⟨⟨Z228,(R u43 Z2413 43),Z6114,Z228⟩,⟨(R u68 Z1002 68),(R u117 Z2785 117),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1375,(R (R Z3180 u58 58) u64 64),Z1375,Z1375⟩,⟨(R u65 Z1694 65),Z3833,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u65 Z431 65),Z2608,Z6322,(R u65 Z431 65)⟩,⟨(R u117 Z1067 117),(R u117 (R u87 Z2845 87) 117),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1464,Z3263,Z1464,Z1464⟩,⟨(R u68 Z1863 68),Z3881,(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩,⟨⟨(R u78 Z687 78),(R u53 Z2724 53),Z6594,(R u78 Z687 78)⟩,⟨(R u87 Z1179 87),(R u121 Z2931 121),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u32 Z1515 32),Z3488,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z1937,(R (R (R (R Z5690 u48 48) u60 60) u112 112) u124 124),Z1937,Z1937⟩⟩,⟨⟨Z882,(R u117 Z2751 117),Z882,Z882⟩,⟨(R u121 Z1279 121),(R u57 Z3012 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u79 Z1591 79),Z3738,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2126 121),(R (R Z5860 u60 60) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10511 ok10511)
